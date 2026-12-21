"""Dual-Rail Silicon Bridge: C++20 AVX-512 (ctypes) + Bounded CUDA NVRTC (sm_89).

Provides:
- Cached ctypes loading of `native/build/e8_voronoi_avx512.{dll,so}` with zero per-call overhead.
- Runtime CUDA NVRTC compilation of `native/e8_voronoi_sm89.cu` with graceful CPU fallback
  when CUDA is unavailable or `CUDA_VISIBLE_DEVICES=-1`.
- Bit-exact verification across Lean 4.37.0 golden vectors, Python/NumPy, C++20 AVX-512,
  and RTX sm_89 NVRTC, plus 0-ULP fused `2E_8` Voronoi dequantize-GEMV cross-ISA parity.
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import os
import pathlib
import platform
import time
from typing import Any

import numpy as np

from polarnestquant.beta_dp import beta_dp, beta_scale_cost, beta_union_two_cost
from polarnestquant.e8_voronoi import (
    decode_2e8_scaled,
    dist_sq_scaled,
    is_2e8,
    mul_g,
    mul_ginv4,
    norm_sq8,
    voronoi_decode,
    voronoi_dequant_gemv_numpy,
    voronoi_encode,
)
from polarnestquant.polar_constr_d import (
    arikan_bhattacharyya,
    check_nsm_hierarchy,
    check_polar_beats_e8,
    constr_d_step,
    log2_det_constr_d,
)
from polarnestquant.qa_ldlq import naive_loss_scaled, qa_loss_scaled, schur_floor_scaled

_NATIVE_LIB: ctypes.CDLL | None = None
_NATIVE_LIB_PATH: pathlib.Path | None = None

KIND_TO_ID: dict[str, int] = {
    "e8_basis_inverse": 0,
    "e8_membership_check": 1,
    "conway_sloane_decode": 2,
    "voronoi_modulo": 3,
    "qa_ldlq_schur": 4,
    "beta_union_cost": 5,
    "beta_bellman_dp": 6,
    "polar_constr_d": 7,
    "arikan_bhattacharyya": 8,
    "nsm_certificate": 9,
}


def repo_root() -> pathlib.Path:
    return pathlib.Path(__file__).resolve().parents[2]


def default_native_lib_path() -> pathlib.Path:
    ext = ".dll" if platform.system() == "Windows" else ".so"
    return repo_root() / "native" / "build" / f"e8_voronoi_avx512{ext}"


def load_native_lib(lib_path: pathlib.Path | None = None) -> ctypes.CDLL | None:
    """Load and cache the C++20 AVX-512 / scalar native shared library."""
    global _NATIVE_LIB, _NATIVE_LIB_PATH
    target = default_native_lib_path() if lib_path is None else pathlib.Path(lib_path)
    if _NATIVE_LIB is not None and _NATIVE_LIB_PATH == target:
        return _NATIVE_LIB
    if not target.exists():
        return None
    lib = ctypes.CDLL(str(target))

    i64_p = ctypes.POINTER(ctypes.c_int64)
    i32_p = ctypes.POINTER(ctypes.c_int32)
    f32_p = ctypes.POINTER(ctypes.c_float)

    lib.pnq_compiled_with_avx512f.argtypes = []
    lib.pnq_compiled_with_avx512f.restype = ctypes.c_int32
    lib.pnq_cpu_has_avx512f.argtypes = []
    lib.pnq_cpu_has_avx512f.restype = ctypes.c_int32

    lib.pnq_mul_g64.argtypes = [i64_p, i64_p]
    lib.pnq_mul_g64.restype = None
    lib.pnq_mul_ginv4_64.argtypes = [i64_p, i64_p]
    lib.pnq_mul_ginv4_64.restype = None
    lib.pnq_is_2e8_64.argtypes = [i64_p]
    lib.pnq_is_2e8_64.restype = ctypes.c_int32
    lib.pnq_norm_sq8_64.argtypes = [i64_p]
    lib.pnq_norm_sq8_64.restype = ctypes.c_int64
    lib.pnq_dist_sq_scaled64.argtypes = [ctypes.c_int64, i64_p, i64_p]
    lib.pnq_dist_sq_scaled64.restype = ctypes.c_int64
    lib.pnq_decode_2e8_scaled64.argtypes = [ctypes.c_int64, i64_p, i64_p]
    lib.pnq_decode_2e8_scaled64.restype = None
    lib.pnq_voronoi_encode64.argtypes = [ctypes.c_int64, i64_p, i64_p]
    lib.pnq_voronoi_encode64.restype = None
    lib.pnq_voronoi_decode64.argtypes = [ctypes.c_int64, i64_p, i64_p]
    lib.pnq_voronoi_decode64.restype = None

    lib.pnq_qa_ldlq_schur64.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, i64_p
    ]
    lib.pnq_qa_ldlq_schur64.restype = None
    lib.pnq_beta_union_cost64.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, i64_p
    ]
    lib.pnq_beta_union_cost64.restype = None
    lib.pnq_beta_dp64.argtypes = [ctypes.c_int64, ctypes.c_int64, i64_p]
    lib.pnq_beta_dp64.restype = None
    lib.pnq_polar_constr_d64.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, i64_p
    ]
    lib.pnq_polar_constr_d64.restype = None
    lib.pnq_arikan_bhattacharyya64.argtypes = [ctypes.c_int64, ctypes.c_int64, i64_p]
    lib.pnq_arikan_bhattacharyya64.restype = None
    lib.pnq_nsm_certificate64.argtypes = [ctypes.c_int64, ctypes.c_int64, i64_p]
    lib.pnq_nsm_certificate64.restype = None

    lib.pnq_voronoi_dequant_gemv_scalar.argtypes = [
        i32_p, f32_p, f32_p, f32_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32
    ]
    lib.pnq_voronoi_dequant_gemv_scalar.restype = None
    lib.pnq_voronoi_dequant_gemv_avx512.argtypes = [
        i32_p, f32_p, f32_p, f32_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32
    ]
    lib.pnq_voronoi_dequant_gemv_avx512.restype = ctypes.c_int32
    lib.pnq_voronoi_dequant_gemv_avx512_soa.argtypes = [
        i32_p, f32_p, f32_p, f32_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32
    ]
    lib.pnq_voronoi_dequant_gemv_avx512_soa.restype = ctypes.c_int32

    _NATIVE_LIB = lib
    _NATIVE_LIB_PATH = target
    return lib


def pack_soa_16(
    codes: np.ndarray, scales: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    """Pack `(M, K_blocks, 8)` codes and `(M, K_blocks)` scales into 16-row AVX-512 SoA layout."""
    m, kb, d = codes.shape
    if m % 16 != 0 or d != 8:
        raise ValueError(f"Expected M%16==0 and D==8, got {codes.shape}")
    # (M/16, 16, K_blocks, 8) -> (M/16, K_blocks, 8, 16)
    c_soa = np.ascontiguousarray(
        codes.reshape(m // 16, 16, kb, 8).transpose(0, 2, 3, 1), dtype=np.int32
    )
    # (M/16, 16, K_blocks) -> (M/16, K_blocks, 16)
    s_soa = np.ascontiguousarray(
        scales.reshape(m // 16, 16, kb).transpose(0, 2, 1), dtype=np.float32
    )
    return c_soa, s_soa


def run_gemv_native(
    codes: np.ndarray,
    scales: np.ndarray,
    x: np.ndarray,
    q: int,
    mode: str = "avx512",
    lib: ctypes.CDLL | None = None,
) -> tuple[np.ndarray, bool]:
    """Run native fused `2E_8` Voronoi dequantize-GEMV (`scalar`, `avx512`, or `avx512_soa`)."""
    native = load_native_lib() if lib is None else lib
    if native is None:
        return voronoi_dequant_gemv_numpy(codes, scales, x, q), False

    c_arr = np.ascontiguousarray(codes, dtype=np.int32)
    s_arr = np.ascontiguousarray(scales, dtype=np.float32)
    x_arr = np.ascontiguousarray(x, dtype=np.float32)
    m_rows, k_blocks, _ = c_arr.shape
    out = np.empty(m_rows, dtype=np.float32)
    i32_p = ctypes.POINTER(ctypes.c_int32)
    f32_p = ctypes.POINTER(ctypes.c_float)

    if mode == "scalar":
        native.pnq_voronoi_dequant_gemv_scalar(
            c_arr.ctypes.data_as(i32_p),
            s_arr.ctypes.data_as(f32_p),
            x_arr.ctypes.data_as(f32_p),
            out.ctypes.data_as(f32_p),
            m_rows,
            k_blocks,
            int(q),
        )
        return out, False

    if mode == "avx512_soa" and m_rows % 16 == 0:
        c_soa, s_soa = pack_soa_16(c_arr, s_arr)
        used = native.pnq_voronoi_dequant_gemv_avx512_soa(
            c_soa.ctypes.data_as(i32_p),
            s_soa.ctypes.data_as(f32_p),
            x_arr.ctypes.data_as(f32_p),
            out.ctypes.data_as(f32_p),
            m_rows,
            k_blocks,
            int(q),
        )
        if used:
            return out, True

    used = native.pnq_voronoi_dequant_gemv_avx512(
        c_arr.ctypes.data_as(i32_p),
        s_arr.ctypes.data_as(f32_p),
        x_arr.ctypes.data_as(f32_p),
        out.ctypes.data_as(f32_p),
        m_rows,
        k_blocks,
        int(q),
    )
    return out, bool(used)


def _eval_row_python(row: dict[str, Any]) -> dict[str, Any]:
    kind = row["kind"]
    if kind == "e8_basis_inverse":
        x = mul_g(row["v"])
        rec4 = mul_ginv4(x)
        return {"x": x, "rec4": rec4, "is_2e8": is_2e8(x), "norm_sq": norm_sq8(x)}
    if kind == "e8_membership_check":
        x = row["x"]
        return {"is_2e8": is_2e8(x), "norm_sq": norm_sq8(x)}
    if kind == "conway_sloane_decode":
        dec = decode_2e8_scaled(row["scale"], row["y"])
        return {
            "decoded": dec,
            "dist_sq_scaled": dist_sq_scaled(row["scale"], row["y"], dec),
            "is_2e8": is_2e8(dec),
            "idempotent": decode_2e8_scaled(1, dec) == dec,
        }
    if kind == "voronoi_modulo":
        x = mul_g(row["v"])
        code = voronoi_encode(row["q"], row["v"])
        dec = voronoi_decode(row["q"], code)
        return {
            "x": x,
            "code": code,
            "decoded": dec,
            "overload": dec != x,
            "norm_sq": norm_sq8(dec),
        }
    if kind == "qa_ldlq_schur":
        h, j, w, u = row["h"], row["j"], row["w"], row["u"]
        qa = qa_loss_scaled(h, j, w, u)
        fl = schur_floor_scaled(h, j, w)
        na = naive_loss_scaled(h, j, w)
        return {
            "qa_loss_scaled": qa,
            "schur_floor_scaled": fl,
            "naive_loss_scaled": na,
            "bias_penalty_scaled": w * w * j * j,
            "qa_beats_naive": qa < na,
        }
    if kind == "beta_union_cost":
        c1 = beta_scale_cost(row["b1"], row["r"], row["r_cov"], row["ov_pen"])
        c2 = beta_scale_cost(row["b2"], row["r"], row["r_cov"], row["ov_pen"])
        best = beta_union_two_cost(row["b1"], row["b2"], row["r"], row["r_cov"], row["ov_pen"])
        return {"c1": c1, "c2": c2, "best_cost": best}
    if kind == "beta_bellman_dp":
        cur = beta_dp(row["k"], row["n"])
        nxt = beta_dp(row["k"] + 1, row["n"])
        return {"dp_cost": cur, "monotone_next": nxt <= cur}
    if kind == "polar_constr_d":
        b0, b1, cy = constr_d_step(row["x"], row["y"])
        return {
            "sum_bit0": b0,
            "sum_bit1": b1,
            "carry": cy,
            "log2_det": log2_det_constr_d(row["n_dim"], row["k0"], row["k1"]),
        }
    if kind == "arikan_bhattacharyya":
        return arikan_bhattacharyya(row["z_num"], row["z_den"])
    if kind == "nsm_certificate":
        b_e8, b_z = check_polar_beats_e8(row["g_num"], row["g_den"])
        return {"hierarchy_ok": check_nsm_hierarchy(), "beats_e8": b_e8, "beats_z": b_z}
    raise ValueError(f"Unknown golden vector kind: {kind}")


def _eval_row_cpp(lib: ctypes.CDLL, row: dict[str, Any]) -> dict[str, Any]:
    arr8 = ctypes.c_int64 * 8
    kind = row["kind"]
    if kind == "e8_basis_inverse":
        v = arr8(*row["v"])
        x = arr8()
        rec4 = arr8()
        lib.pnq_mul_g64(v, x)
        lib.pnq_mul_ginv4_64(x, rec4)
        return {
            "x": list(x),
            "rec4": list(rec4),
            "is_2e8": bool(lib.pnq_is_2e8_64(x)),
            "norm_sq": int(lib.pnq_norm_sq8_64(x)),
        }
    if kind == "e8_membership_check":
        x = arr8(*row["x"])
        return {
            "is_2e8": bool(lib.pnq_is_2e8_64(x)),
            "norm_sq": int(lib.pnq_norm_sq8_64(x)),
        }
    if kind == "conway_sloane_decode":
        y = arr8(*row["y"])
        dec = arr8()
        dec2 = arr8()
        lib.pnq_decode_2e8_scaled64(row["scale"], y, dec)
        lib.pnq_decode_2e8_scaled64(1, dec, dec2)
        return {
            "decoded": list(dec),
            "dist_sq_scaled": int(lib.pnq_dist_sq_scaled64(row["scale"], y, dec)),
            "is_2e8": bool(lib.pnq_is_2e8_64(dec)),
            "idempotent": list(dec2) == list(dec),
        }
    if kind == "voronoi_modulo":
        v = arr8(*row["v"])
        x = arr8()
        code = arr8()
        dec = arr8()
        lib.pnq_mul_g64(v, x)
        lib.pnq_voronoi_encode64(row["q"], v, code)
        lib.pnq_voronoi_decode64(row["q"], code, dec)
        return {
            "x": list(x),
            "code": list(code),
            "decoded": list(dec),
            "overload": list(dec) != list(x),
            "norm_sq": int(lib.pnq_norm_sq8_64(dec)),
        }
    if kind == "qa_ldlq_schur":
        out = (ctypes.c_int64 * 5)()
        lib.pnq_qa_ldlq_schur64(row["h"], row["j"], row["w"], row["u"], out)
        return {
            "qa_loss_scaled": int(out[0]),
            "schur_floor_scaled": int(out[1]),
            "naive_loss_scaled": int(out[2]),
            "bias_penalty_scaled": int(out[3]),
            "qa_beats_naive": bool(out[4]),
        }
    if kind == "beta_union_cost":
        out = (ctypes.c_int64 * 3)()
        lib.pnq_beta_union_cost64(
            row["b1"], row["b2"], row["r"], row["r_cov"], row["ov_pen"], out
        )
        return {"c1": int(out[0]), "c2": int(out[1]), "best_cost": int(out[2])}
    if kind == "beta_bellman_dp":
        out = (ctypes.c_int64 * 2)()
        lib.pnq_beta_dp64(row["k"], row["n"], out)
        return {"dp_cost": int(out[0]), "monotone_next": bool(out[1])}
    if kind == "polar_constr_d":
        out = (ctypes.c_int64 * 4)()
        lib.pnq_polar_constr_d64(row["x"], row["y"], row["n_dim"], row["k0"], row["k1"], out)
        return {
            "sum_bit0": int(out[0]),
            "sum_bit1": int(out[1]),
            "carry": int(out[2]),
            "log2_det": int(out[3]),
        }
    if kind == "arikan_bhattacharyya":
        out = (ctypes.c_int64 * 6)()
        lib.pnq_arikan_bhattacharyya64(row["z_num"], row["z_den"], out)
        return {
            "z_plus_num": int(out[0]),
            "z_plus_den": int(out[1]),
            "z_minus_num": int(out[2]),
            "z_minus_den": int(out[3]),
            "plus_strict_decay": bool(out[4]),
            "minus_lt_one": bool(out[5]),
        }
    if kind == "nsm_certificate":
        out = (ctypes.c_int64 * 3)()
        lib.pnq_nsm_certificate64(row["g_num"], row["g_den"], out)
        return {
            "hierarchy_ok": bool(out[0]),
            "beats_e8": bool(out[1]),
            "beats_z": bool(out[2]),
        }
    raise ValueError(f"Unknown kind: {kind}")


def _find_nvrtc_dll_dir() -> pathlib.Path | None:
    env_dir = os.environ.get("PNQ_NVRTC_DIR")
    candidates: list[pathlib.Path] = []
    if env_dir:
        candidates.append(pathlib.Path(env_dir))
    if platform.system() == "Windows":
        local_app = os.environ.get("LOCALAPPDATA", "")
        if local_app:
            candidates.append(pathlib.Path(local_app) / "Programs" / "Ollama" / "lib" / "ollama" / "cuda_v13")
        cuda_path = os.environ.get("CUDA_PATH", "")
        if cuda_path:
            candidates.append(pathlib.Path(cuda_path) / "bin")
    else:
        candidates.extend([pathlib.Path("/usr/local/cuda/lib64"), pathlib.Path("/usr/lib/x86_64-linux-gnu")])
    for c in candidates:
        if c.is_dir():
            for pat in ("nvrtc64_130_0.dll", "nvrtc64_*.dll", "libnvrtc.so*"):
                if list(c.glob(pat)):
                    return c
    return None


class Sm89NvrtcRunner:
    """Minimal zero-dependency ctypes wrapper for CUDA Driver API + NVRTC sm_89."""

    def __init__(self, cu_path: pathlib.Path, arch: str = "sm_89") -> None:
        self.cu_path = cu_path
        self.arch = arch
        self.available = False
        self.fallback_reason: str | None = None
        self.device_name: str = ""
        self.cc_major: int = 0
        self.cc_minor: int = 0
        self.local_size_bytes: dict[str, int] = {}
        self.num_regs: dict[str, int] = {}
        self._ctx = ctypes.c_void_p()
        self._mod = ctypes.c_void_p()
        self._fn_golden = ctypes.c_void_p()
        self._fn_gemv = ctypes.c_void_p()
        self._cuda: ctypes.CDLL | None = None
        self._init_runtime()

    def _check_cu(self, rc: int, op: str) -> None:
        if rc != 0:
            raise RuntimeError(f"CUDA driver call {op} failed with rc={rc}")

    def _init_runtime(self) -> None:
        if os.environ.get("CUDA_VISIBLE_DEVICES", "").strip() == "-1":
            self.fallback_reason = "CUDA_VISIBLE_DEVICES=-1"
            return
        nvrtc_dir = _find_nvrtc_dll_dir()
        if nvrtc_dir is None:
            self.fallback_reason = "nvrtc_library_not_found"
            return
        try:
            if platform.system() == "Windows":
                os.environ["PATH"] = str(nvrtc_dir) + os.pathsep + os.environ.get("PATH", "")
                ctypes.windll.kernel32.SetDllDirectoryA(str(nvrtc_dir).encode("utf-8"))
                builtins_list = sorted(nvrtc_dir.glob("nvrtc-builtins64_*.dll"))
                if builtins_list:
                    ctypes.CDLL(str(builtins_list[0]))
                nvrtc_dlls = [
                    p for p in sorted(nvrtc_dir.glob("nvrtc64_*.dll")) if ".alt." not in p.name.lower()
                ]
                if not nvrtc_dlls:
                    self.fallback_reason = "nvrtc_dll_missing"
                    return
                nvrtc = ctypes.CDLL(str(nvrtc_dlls[0]))
                cuda = ctypes.CDLL("nvcuda.dll")
            else:
                nvrtc_sos = sorted(nvrtc_dir.glob("libnvrtc.so*"))
                nvrtc = ctypes.CDLL(str(nvrtc_sos[0]))
                cuda = ctypes.CDLL("libcuda.so.1")
        except OSError as exc:
            self.fallback_reason = f"dll_load_error: {exc}"
            return

        # Compile CUDA source to CUBIN targeting sm_89 (or detected device SM).
        self._cuda = cuda
        cuda.cuInit.argtypes = [ctypes.c_uint]
        cuda.cuDeviceGetCount.argtypes = [ctypes.POINTER(ctypes.c_int)]
        cuda.cuDeviceGet.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int]
        cuda.cuDeviceGetName.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int]
        cuda.cuDeviceGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_int]
        cuda.cuDevicePrimaryCtxRetain.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_int]
        cuda.cuDevicePrimaryCtxRelease_v2.argtypes = [ctypes.c_int]
        cuda.cuCtxSetCurrent.argtypes = [ctypes.c_void_p]
        cuda.cuCtxSynchronize.argtypes = []
        cuda.cuModuleLoadData.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]
        cuda.cuModuleUnload.argtypes = [ctypes.c_void_p]
        cuda.cuModuleGetFunction.argtypes = [
            ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_char_p
        ]
        cuda.cuFuncGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_void_p]
        cuda.cuMemAlloc_v2.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_size_t]
        cuda.cuMemFree_v2.argtypes = [ctypes.c_uint64]
        cuda.cuMemcpyHtoD_v2.argtypes = [ctypes.c_uint64, ctypes.c_void_p, ctypes.c_size_t]
        cuda.cuMemcpyDtoH_v2.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_size_t]
        cuda.cuEventCreate.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_uint]
        cuda.cuEventDestroy_v2.argtypes = [ctypes.c_void_p]
        cuda.cuEventRecord.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        cuda.cuEventSynchronize.argtypes = [ctypes.c_void_p]
        cuda.cuEventElapsedTime.argtypes = [ctypes.POINTER(ctypes.c_float), ctypes.c_void_p, ctypes.c_void_p]
        cuda.cuLaunchKernel.argtypes = [
            ctypes.c_void_p,
            ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
            ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
            ctypes.c_uint, ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(ctypes.c_void_p),
        ]
        nvrtc.nvrtcCreateProgram.argtypes = [
            ctypes.POINTER(ctypes.c_void_p), ctypes.c_char_p, ctypes.c_char_p,
            ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p,
        ]
        nvrtc.nvrtcCompileProgram.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(ctypes.c_char_p)]
        nvrtc.nvrtcGetProgramLogSize.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t)]
        nvrtc.nvrtcGetProgramLog.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        nvrtc.nvrtcGetCUBINSize.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t)]
        nvrtc.nvrtcGetCUBIN.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        nvrtc.nvrtcGetPTXSize.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t)]
        nvrtc.nvrtcGetPTX.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        nvrtc.nvrtcDestroyProgram.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
        try:
            self._check_cu(cuda.cuInit(0), "cuInit")
            dev_count = ctypes.c_int(0)
            self._check_cu(cuda.cuDeviceGetCount(ctypes.byref(dev_count)), "cuDeviceGetCount")
            if dev_count.value <= 0:
                self.fallback_reason = "no_cuda_devices"
                return
            dev = ctypes.c_int(0)
            self._check_cu(cuda.cuDeviceGet(ctypes.byref(dev), 0), "cuDeviceGet")
            name_buf = ctypes.create_string_buffer(256)
            self._check_cu(cuda.cuDeviceGetName(name_buf, 256, dev), "cuDeviceGetName")
            self.device_name = name_buf.value.decode("utf-8", errors="replace")
            maj = ctypes.c_int(0)
            mn = ctypes.c_int(0)
            # CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR = 75, MINOR = 76
            self._check_cu(cuda.cuDeviceGetAttribute(ctypes.byref(maj), 75, dev), "cc_major")
            self._check_cu(cuda.cuDeviceGetAttribute(ctypes.byref(mn), 76, dev), "cc_minor")
            self.cc_major, self.cc_minor = maj.value, mn.value
            target_arch = f"sm_{self.cc_major}{self.cc_minor}" if self.arch == "auto" else self.arch

            # Create primary context
            ctx = ctypes.c_void_p()
            self._check_cu(cuda.cuDevicePrimaryCtxRetain(ctypes.byref(ctx), dev), "cuDevicePrimaryCtxRetain")
            self._ctx = ctx
            self._dev = dev
            self._check_cu(cuda.cuCtxSetCurrent(ctx), "cuCtxSetCurrent")

            src = self.cu_path.read_text(encoding="utf-8").encode("utf-8")
            prog = ctypes.c_void_p()
            rc = nvrtc.nvrtcCreateProgram(
                ctypes.byref(prog), src, b"e8_voronoi_sm89.cu", 0, None, None
            )
            if rc != 0:
                raise RuntimeError(f"nvrtcCreateProgram failed rc={rc}")
            opts = (ctypes.c_char_p * 2)(
                f"--gpu-architecture={target_arch}".encode("utf-8"),
                b"--fmad=false",
            )
            rc = nvrtc.nvrtcCompileProgram(prog, 2, opts)
            if rc != 0:
                log_sz = ctypes.c_size_t(0)
                nvrtc.nvrtcGetProgramLogSize(prog, ctypes.byref(log_sz))
                log_buf = ctypes.create_string_buffer(max(1, log_sz.value))
                nvrtc.nvrtcGetProgramLog(prog, log_buf)
                nvrtc.nvrtcDestroyProgram(ctypes.byref(prog))
                raise RuntimeError(f"nvrtcCompileProgram rc={rc}: {log_buf.value.decode('utf-8', 'replace')}")

            cubin_sz = ctypes.c_size_t(0)
            rc = nvrtc.nvrtcGetCUBINSize(prog, ctypes.byref(cubin_sz))
            if rc != 0 or cubin_sz.value == 0:
                # Fallback to PTX if CUBIN unavailable
                ptx_sz = ctypes.c_size_t(0)
                nvrtc.nvrtcGetPTXSize(prog, ctypes.byref(ptx_sz))
                buf = ctypes.create_string_buffer(ptx_sz.value)
                nvrtc.nvrtcGetPTX(prog, buf)
            else:
                buf = ctypes.create_string_buffer(cubin_sz.value)
                rc = nvrtc.nvrtcGetCUBIN(prog, buf)
                if rc != 0:
                    raise RuntimeError(f"nvrtcGetCUBIN rc={rc}")
            nvrtc.nvrtcDestroyProgram(ctypes.byref(prog))

            mod = ctypes.c_void_p()
            self._check_cu(cuda.cuModuleLoadData(ctypes.byref(mod), buf), "cuModuleLoadData")
            self._mod = mod

            for fname, attr_name in (
                (b"pnq_sm89_eval_golden", "_fn_golden"),
                (b"pnq_sm89_voronoi_dequant_gemv", "_fn_gemv"),
            ):
                fn = ctypes.c_void_p()
                self._check_cu(cuda.cuModuleGetFunction(ctypes.byref(fn), mod, fname), fname.decode())
                setattr(self, attr_name, fn)
                loc_sz = ctypes.c_int(0)
                nregs = ctypes.c_int(0)
                # CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES = 2, NUM_REGS = 4
                self._check_cu(cuda.cuFuncGetAttribute(ctypes.byref(loc_sz), 2, fn), "local_size")
                self._check_cu(cuda.cuFuncGetAttribute(ctypes.byref(nregs), 4, fn), "num_regs")
                self.local_size_bytes[fname.decode()] = loc_sz.value
                self.num_regs[fname.decode()] = nregs.value

            self.available = True
        except Exception as exc:
            self.fallback_reason = str(exc)
            self.close()

    def close(self) -> None:
        if self._cuda is not None:
            if self._mod.value:
                self._cuda.cuModuleUnload(self._mod)
                self._mod = ctypes.c_void_p()
            if self._ctx.value:
                self._cuda.cuDevicePrimaryCtxRelease_v2(self._dev)
                self._ctx = ctypes.c_void_p()

    def eval_golden_batch(self, rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
        assert self.available and self._cuda is not None
        cuda = self._cuda
        n_rows = len(rows)
        kinds = np.zeros(n_rows, dtype=np.int32)
        inputs = np.zeros((n_rows, 16), dtype=np.int64)
        for i, row in enumerate(rows):
            k = row["kind"]
            kinds[i] = KIND_TO_ID[k]
            if k == "e8_basis_inverse":
                inputs[i, :8] = row["v"]
            elif k == "e8_membership_check":
                inputs[i, :8] = row["x"]
            elif k == "conway_sloane_decode":
                inputs[i, 0] = row["scale"]
                inputs[i, 1:9] = row["y"]
            elif k == "voronoi_modulo":
                inputs[i, 0] = row["q"]
                inputs[i, 1:9] = row["v"]
            elif k == "qa_ldlq_schur":
                inputs[i, :4] = [row["h"], row["j"], row["w"], row["u"]]
            elif k == "beta_union_cost":
                inputs[i, :5] = [row["b1"], row["b2"], row["r"], row["r_cov"], row["ov_pen"]]
            elif k == "beta_bellman_dp":
                inputs[i, :2] = [row["k"], row["n"]]
            elif k == "polar_constr_d":
                inputs[i, :5] = [row["x"], row["y"], row["n_dim"], row["k0"], row["k1"]]
            elif k == "arikan_bhattacharyya":
                inputs[i, :2] = [row["z_num"], row["z_den"]]
            elif k == "nsm_certificate":
                inputs[i, :2] = [row["g_num"], row["g_den"]]

        outputs = np.zeros((n_rows, 28), dtype=np.int64)
        d_kinds = ctypes.c_uint64(0)
        d_in = ctypes.c_uint64(0)
        d_out = ctypes.c_uint64(0)
        try:
            self._check_cu(cuda.cuMemAlloc_v2(ctypes.byref(d_kinds), kinds.nbytes), "alloc kinds")
            self._check_cu(cuda.cuMemAlloc_v2(ctypes.byref(d_in), inputs.nbytes), "alloc in")
            self._check_cu(cuda.cuMemAlloc_v2(ctypes.byref(d_out), outputs.nbytes), "alloc out")
            self._check_cu(cuda.cuMemcpyHtoD_v2(d_kinds, kinds.ctypes.data, kinds.nbytes), "htod kinds")
            self._check_cu(cuda.cuMemcpyHtoD_v2(d_in, inputs.ctypes.data, inputs.nbytes), "htod in")

            c_nrows = ctypes.c_int(n_rows)
            params = (ctypes.c_void_p * 4)(
                ctypes.addressof(d_kinds),
                ctypes.addressof(d_in),
                ctypes.addressof(d_out),
                ctypes.addressof(c_nrows),
            )
            block = 64
            grid = (n_rows + block - 1) // block
            self._check_cu(
                cuda.cuLaunchKernel(
                    self._fn_golden, grid, 1, 1, block, 1, 1, 0, None, params, None
                ),
                "launch golden",
            )
            self._check_cu(cuda.cuCtxSynchronize(), "sync golden")
            self._check_cu(cuda.cuMemcpyDtoH_v2(outputs.ctypes.data, d_out, outputs.nbytes), "dtoh out")
        finally:
            if d_kinds.value:
                cuda.cuMemFree_v2(d_kinds)
            if d_in.value:
                cuda.cuMemFree_v2(d_in)
            if d_out.value:
                cuda.cuMemFree_v2(d_out)

        decoded_rows: list[dict[str, Any]] = []
        for i, row in enumerate(rows):
            k = row["kind"]
            o = outputs[i]
            if k == "e8_basis_inverse":
                decoded_rows.append({
                    "x": [int(v) for v in o[0:8]],
                    "rec4": [int(v) for v in o[8:16]],
                    "is_2e8": bool(o[16]),
                    "norm_sq": int(o[17]),
                })
            elif k == "e8_membership_check":
                decoded_rows.append({"is_2e8": bool(o[0]), "norm_sq": int(o[1])})
            elif k == "conway_sloane_decode":
                decoded_rows.append({
                    "decoded": [int(v) for v in o[0:8]],
                    "dist_sq_scaled": int(o[8]),
                    "is_2e8": bool(o[9]),
                    "idempotent": bool(o[10]),
                })
            elif k == "voronoi_modulo":
                decoded_rows.append({
                    "x": [int(v) for v in o[0:8]],
                    "code": [int(v) for v in o[8:16]],
                    "decoded": [int(v) for v in o[16:24]],
                    "overload": bool(o[24]),
                    "norm_sq": int(o[25]),
                })
            elif k == "qa_ldlq_schur":
                decoded_rows.append({
                    "qa_loss_scaled": int(o[0]),
                    "schur_floor_scaled": int(o[1]),
                    "naive_loss_scaled": int(o[2]),
                    "bias_penalty_scaled": int(o[3]),
                    "qa_beats_naive": bool(o[4]),
                })
            elif k == "beta_union_cost":
                decoded_rows.append({"c1": int(o[0]), "c2": int(o[1]), "best_cost": int(o[2])})
            elif k == "beta_bellman_dp":
                decoded_rows.append({"dp_cost": int(o[0]), "monotone_next": bool(o[1])})
            elif k == "polar_constr_d":
                decoded_rows.append({
                    "sum_bit0": int(o[0]),
                    "sum_bit1": int(o[1]),
                    "carry": int(o[2]),
                    "log2_det": int(o[3]),
                })
            elif k == "arikan_bhattacharyya":
                decoded_rows.append({
                    "z_plus_num": int(o[0]),
                    "z_plus_den": int(o[1]),
                    "z_minus_num": int(o[2]),
                    "z_minus_den": int(o[3]),
                    "plus_strict_decay": bool(o[4]),
                    "minus_lt_one": bool(o[5]),
                })
            elif k == "nsm_certificate":
                decoded_rows.append({
                    "hierarchy_ok": bool(o[0]),
                    "beats_e8": bool(o[1]),
                    "beats_z": bool(o[2]),
                })
        return decoded_rows

    def run_gemv(
        self,
        codes: np.ndarray,
        scales: np.ndarray,
        x: np.ndarray,
        q: int,
        warmup: int = 0,
        repeats: int = 1,
    ) -> tuple[np.ndarray, float]:
        """Run fused `2E_8` Voronoi dequantize-GEMV on sm_89 and return `(out, median_ms)`."""
        assert self.available and self._cuda is not None
        cuda = self._cuda
        c_arr = np.ascontiguousarray(codes, dtype=np.int32)
        s_arr = np.ascontiguousarray(scales, dtype=np.float32)
        x_arr = np.ascontiguousarray(x, dtype=np.float32)
        m_rows, k_blocks, _ = c_arr.shape
        out = np.empty(m_rows, dtype=np.float32)

        d_c = ctypes.c_uint64(0)
        d_s = ctypes.c_uint64(0)
        d_x = ctypes.c_uint64(0)
        d_o = ctypes.c_uint64(0)
        ev_s = ctypes.c_void_p()
        ev_e = ctypes.c_void_p()
        try:
            self._check_cu(cuda.cuMemAlloc_v2(ctypes.byref(d_c), c_arr.nbytes), "alloc c")
            self._check_cu(cuda.cuMemAlloc_v2(ctypes.byref(d_s), s_arr.nbytes), "alloc s")
            self._check_cu(cuda.cuMemAlloc_v2(ctypes.byref(d_x), x_arr.nbytes), "alloc x")
            self._check_cu(cuda.cuMemAlloc_v2(ctypes.byref(d_o), out.nbytes), "alloc o")
            self._check_cu(cuda.cuMemcpyHtoD_v2(d_c, c_arr.ctypes.data, c_arr.nbytes), "htod c")
            self._check_cu(cuda.cuMemcpyHtoD_v2(d_s, s_arr.ctypes.data, s_arr.nbytes), "htod s")
            self._check_cu(cuda.cuMemcpyHtoD_v2(d_x, x_arr.ctypes.data, x_arr.nbytes), "htod x")

            c_m = ctypes.c_int(m_rows)
            c_kb = ctypes.c_int(k_blocks)
            c_q = ctypes.c_int(int(q))
            params = (ctypes.c_void_p * 7)(
                ctypes.addressof(d_c),
                ctypes.addressof(d_s),
                ctypes.addressof(d_x),
                ctypes.addressof(d_o),
                ctypes.addressof(c_m),
                ctypes.addressof(c_kb),
                ctypes.addressof(c_q),
            )
            block = 256
            grid = (m_rows + block - 1) // block

            for _ in range(warmup):
                self._check_cu(
                    cuda.cuLaunchKernel(
                        self._fn_gemv, grid, 1, 1, block, 1, 1, 0, None, params, None
                    ),
                    "warmup gemv",
                )
            self._check_cu(cuda.cuCtxSynchronize(), "sync warmup")

            self._check_cu(cuda.cuEventCreate(ctypes.byref(ev_s), 0), "ev_s")
            self._check_cu(cuda.cuEventCreate(ctypes.byref(ev_e), 0), "ev_e")
            times_ms: list[float] = []
            for _ in range(max(1, repeats)):
                self._check_cu(cuda.cuEventRecord(ev_s, None), "rec_s")
                self._check_cu(
                    cuda.cuLaunchKernel(
                        self._fn_gemv, grid, 1, 1, block, 1, 1, 0, None, params, None
                    ),
                    "launch gemv",
                )
                self._check_cu(cuda.cuEventRecord(ev_e, None), "rec_e")
                self._check_cu(cuda.cuEventSynchronize(ev_e), "sync_e")
                ms = ctypes.c_float(0.0)
                self._check_cu(cuda.cuEventElapsedTime(ctypes.byref(ms), ev_s, ev_e), "elapsed")
                times_ms.append(float(ms.value))

            self._check_cu(cuda.cuMemcpyDtoH_v2(out.ctypes.data, d_o, out.nbytes), "dtoh o")
            return out, float(np.median(times_ms))
        finally:
            if ev_s.value:
                cuda.cuEventDestroy_v2(ev_s)
            if ev_e.value:
                cuda.cuEventDestroy_v2(ev_e)
            if d_c.value:
                cuda.cuMemFree_v2(d_c)
            if d_s.value:
                cuda.cuMemFree_v2(d_s)
            if d_x.value:
                cuda.cuMemFree_v2(d_x)
            if d_o.value:
                cuda.cuMemFree_v2(d_o)


def _compare_fields(expected: dict[str, Any], actual: dict[str, Any]) -> list[str]:
    diffs: list[str] = []
    for k, v in actual.items():
        if expected.get(k) != v:
            diffs.append(f"{k}: expected={expected.get(k)!r}, actual={v!r}")
    return diffs


def verify_golden_vectors(
    golden_path: pathlib.Path,
    enable_gpu: bool = False,
    gemv_benchmark: bool = False,
) -> dict[str, Any]:
    """Verify bit-exact parity across Lean 4.37.0, Python/NumPy, C++20 AVX-512, and RTX sm_89."""
    raw = golden_path.read_bytes()
    gv_sha256 = hashlib.sha256(raw).hexdigest()
    doc = json.loads(raw.decode("utf-8"))
    rows: list[dict[str, Any]] = doc["vectors"]

    # 1. Python/NumPy backend
    py_mismatches: list[str] = []
    for row in rows:
        got = _eval_row_python(row)
        diffs = _compare_fields(row, got)
        if diffs:
            py_mismatches.append(f"{row['name']}: {'; '.join(diffs)}")

    # 2. C++20 AVX-512 / scalar native backend
    lib = load_native_lib()
    cpp_available = lib is not None
    cpp_mismatches: list[str] = []
    compiled_avx512 = False
    cpu_avx512 = False
    if lib is not None:
        compiled_avx512 = bool(lib.pnq_compiled_with_avx512f())
        cpu_avx512 = bool(lib.pnq_cpu_has_avx512f())
        for row in rows:
            got = _eval_row_cpp(lib, row)
            diffs = _compare_fields(row, got)
            if diffs:
                cpp_mismatches.append(f"{row['name']}: {'; '.join(diffs)}")

    # 3. Bounded RTX sm_89 NVRTC backend
    gpu_available = False
    gpu_mismatches: list[str] = []
    gpu_meta: dict[str, Any] = {"enabled_requested": bool(enable_gpu)}
    gpu_runner: Sm89NvrtcRunner | None = None
    if enable_gpu:
        gpu_runner = Sm89NvrtcRunner(repo_root() / "native" / "e8_voronoi_sm89.cu", arch="sm_89")
        gpu_available = gpu_runner.available
        gpu_meta.update({
            "available": gpu_runner.available,
            "fallback_reason": gpu_runner.fallback_reason,
            "device_name": gpu_runner.device_name,
            "compute_capability": f"{gpu_runner.cc_major}.{gpu_runner.cc_minor}",
            "local_size_bytes": gpu_runner.local_size_bytes,
            "num_regs": gpu_runner.num_regs,
        })
        if gpu_runner.available:
            gpu_outs = gpu_runner.eval_golden_batch(rows)
            for row, got in zip(rows, gpu_outs, strict=True):
                diffs = _compare_fields(row, got)
                if diffs:
                    gpu_mismatches.append(f"{row['name']}: {'; '.join(diffs)}")

    # 4. Cross-ISA 0-ULP fused 2E_8 Voronoi dequantize-GEMV parity check
    rng = np.random.default_rng(20261221)
    m_test, kb_test, q_test = 64, 16, 8
    codes_t = rng.integers(0, q_test, size=(m_test, kb_test, 8), dtype=np.int32)
    scales_t = rng.uniform(0.05, 0.5, size=(m_test, kb_test)).astype(np.float32)
    x_t = rng.uniform(-1.0, 1.0, size=(kb_test * 8,)).astype(np.float32)

    out_np = voronoi_dequant_gemv_numpy(codes_t, scales_t, x_t, q_test)
    gemv_parity: dict[str, Any] = {"m_rows": m_test, "k_blocks": kb_test, "q": q_test}
    if lib is not None:
        out_sc, _ = run_gemv_native(codes_t, scales_t, x_t, q_test, mode="scalar", lib=lib)
        out_avx, used_avx = run_gemv_native(codes_t, scales_t, x_t, q_test, mode="avx512", lib=lib)
        out_soa, used_soa = run_gemv_native(codes_t, scales_t, x_t, q_test, mode="avx512_soa", lib=lib)
        gemv_parity["cpp_scalar_vs_numpy_bit_exact"] = bool(
            np.array_equal(out_np.view(np.uint32), out_sc.view(np.uint32))
        )
        gemv_parity["cpp_avx512_vs_numpy_bit_exact"] = bool(
            np.array_equal(out_np.view(np.uint32), out_avx.view(np.uint32))
        )
        gemv_parity["cpp_avx512_soa_vs_numpy_bit_exact"] = bool(
            np.array_equal(out_np.view(np.uint32), out_soa.view(np.uint32))
        )
        gemv_parity["used_avx512"] = bool(used_avx)
        gemv_parity["used_avx512_soa"] = bool(used_soa)
    if gpu_runner is not None and gpu_runner.available:
        out_gpu, _ = gpu_runner.run_gemv(codes_t, scales_t, x_t, q_test, warmup=2, repeats=3)
        gemv_parity["sm89_vs_numpy_bit_exact"] = bool(
            np.array_equal(out_np.view(np.uint32), out_gpu.view(np.uint32))
        )

    # 5. Optional throughput measurement (AVX-512 & sm_89 vs scalar)
    throughput: dict[str, Any] | None = None
    if gemv_benchmark and lib is not None:
        m_b, kb_b, q_b = 4096, 128, 8
        c_b = np.ascontiguousarray(rng.integers(0, q_b, size=(m_b, kb_b, 8), dtype=np.int32))
        s_b = np.ascontiguousarray(rng.uniform(0.05, 0.5, size=(m_b, kb_b)).astype(np.float32))
        x_b = np.ascontiguousarray(rng.uniform(-1.0, 1.0, size=(kb_b * 8,)).astype(np.float32))
        c_soa, s_soa = pack_soa_16(c_b, s_b)
        o_sc = np.empty(m_b, dtype=np.float32)
        o_avx = np.empty(m_b, dtype=np.float32)
        o_soa = np.empty(m_b, dtype=np.float32)
        i32_p = ctypes.POINTER(ctypes.c_int32)
        f32_p = ctypes.POINTER(ctypes.c_float)
        p_c = c_b.ctypes.data_as(i32_p)
        p_s = s_b.ctypes.data_as(f32_p)
        p_x = x_b.ctypes.data_as(f32_p)
        p_c_soa = c_soa.ctypes.data_as(i32_p)
        p_s_soa = s_soa.ctypes.data_as(f32_p)
        p_osc = o_sc.ctypes.data_as(f32_p)
        p_oavx = o_avx.ctypes.data_as(f32_p)
        p_osoa = o_soa.ctypes.data_as(f32_p)

        # Warmup + timed trials (pre-bound pointers, >= 100 us per call)
        for _ in range(3):
            lib.pnq_voronoi_dequant_gemv_scalar(p_c, p_s, p_x, p_osc, m_b, kb_b, q_b)
            lib.pnq_voronoi_dequant_gemv_avx512(p_c, p_s, p_x, p_oavx, m_b, kb_b, q_b)
            lib.pnq_voronoi_dequant_gemv_avx512_soa(p_c_soa, p_s_soa, p_x, p_osoa, m_b, kb_b, q_b)

        sc_times, avx_times, soa_times = [], [], []
        for _ in range(9):
            t0 = time.perf_counter()
            lib.pnq_voronoi_dequant_gemv_scalar(p_c, p_s, p_x, p_osc, m_b, kb_b, q_b)
            sc_times.append((time.perf_counter() - t0) * 1e3)
            t0 = time.perf_counter()
            lib.pnq_voronoi_dequant_gemv_avx512(p_c, p_s, p_x, p_oavx, m_b, kb_b, q_b)
            avx_times.append((time.perf_counter() - t0) * 1e3)
            t0 = time.perf_counter()
            lib.pnq_voronoi_dequant_gemv_avx512_soa(p_c_soa, p_s_soa, p_x, p_osoa, m_b, kb_b, q_b)
            soa_times.append((time.perf_counter() - t0) * 1e3)

        med_sc = float(np.median(sc_times))
        med_avx = float(np.median(avx_times))
        med_soa = float(np.median(soa_times))
        total_elems = float(m_b * kb_b * 8)
        throughput = {
            "shape": [m_b, kb_b * 8],
            "q": q_b,
            "total_weights": int(total_elems),
            "scalar_median_ms": med_sc,
            "avx512_gather_median_ms": med_avx,
            "avx512_soa_median_ms": med_soa,
            "avx512_gather_speedup_vs_scalar": med_sc / max(med_avx, 1e-9),
            "avx512_soa_speedup_vs_scalar": med_sc / max(med_soa, 1e-9),
            "avx512_soa_gweights_per_sec": (total_elems / (med_soa * 1e-3)) / 1e9,
            "bench_avx512_soa_vs_scalar_bit_exact": bool(
                np.array_equal(o_sc.view(np.uint32), o_soa.view(np.uint32))
            ),
        }
        if gpu_runner is not None and gpu_runner.available:
            o_gpu, med_gpu = gpu_runner.run_gemv(c_b, s_b, x_b, q_b, warmup=20, repeats=30)
            throughput["sm89_median_ms"] = med_gpu
            throughput["sm89_speedup_vs_scalar"] = med_sc / max(med_gpu, 1e-9)
            throughput["sm89_gweights_per_sec"] = (total_elems / (med_gpu * 1e-3)) / 1e9
            throughput["bench_sm89_vs_scalar_bit_exact"] = bool(
                np.array_equal(o_sc.view(np.uint32), o_gpu.view(np.uint32))
            )

    if gpu_runner is not None:
        gpu_runner.close()

    all_ok = (
        len(py_mismatches) == 0
        and (not cpp_available or len(cpp_mismatches) == 0)
        and (not gpu_available or len(gpu_mismatches) == 0)
        and all(
            bool(v)
            for k, v in gemv_parity.items()
            if k.endswith("_bit_exact")
        )
    )
    return {
        "schema_version": "polar-nest-quant-silicon-parity-v1",
        "golden_vectors_sha256": gv_sha256,
        "vector_count": len(rows),
        "all_backends_bit_exact": all_ok,
        "backends": {
            "lean4": {"toolchain": doc.get("lean_toolchain"), "vector_count": len(rows)},
            "python_numpy": {"mismatch_count": len(py_mismatches), "mismatches": py_mismatches},
            "cpp20_avx512": {
                "available": cpp_available,
                "compiled_avx512f": compiled_avx512,
                "cpu_avx512f": cpu_avx512,
                "mismatch_count": len(cpp_mismatches),
                "mismatches": cpp_mismatches,
            },
            "cuda_sm89_nvrtc": {
                **gpu_meta,
                "mismatch_count": len(gpu_mismatches),
                "mismatches": gpu_mismatches,
            },
        },
        "gemv_cross_isa_parity": gemv_parity,
        "throughput": throughput,
    }
