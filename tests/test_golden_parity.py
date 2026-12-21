"""Bit-exact parity tests across Lean 4.37.0 golden vectors, Python/NumPy, C++20, and receipts."""

from __future__ import annotations

import hashlib
import json
import pathlib

import yaml

from polarnestquant.silicon import verify_golden_vectors

ROOT = pathlib.Path(__file__).resolve().parents[1]


def test_golden_vectors_sha256_and_count() -> None:
    gv_path = ROOT / "artifacts" / "golden_vectors.json"
    sha_path = ROOT / "artifacts" / "golden_vectors.json.sha256"
    raw = gv_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    pinned_sha = sha_path.read_text(encoding="utf-8").strip().split()[0]
    assert actual_sha == pinned_sha
    doc = json.loads(raw.decode("utf-8"))
    assert doc["vector_count"] >= 24
    assert len(doc["vectors"]) == doc["vector_count"]


def test_live_golden_vector_parity_python_and_native() -> None:
    gv_path = ROOT / "artifacts" / "golden_vectors.json"
    receipt = verify_golden_vectors(gv_path, enable_gpu=False, gemv_benchmark=False)
    assert receipt["vector_count"] >= 24
    assert receipt["backends"]["python_numpy"]["mismatch_count"] == 0
    if receipt["backends"]["cpp20_avx512"]["available"]:
        assert receipt["backends"]["cpp20_avx512"]["mismatch_count"] == 0
        gp = receipt["gemv_cross_isa_parity"]
        assert gp["cpp_scalar_vs_numpy_bit_exact"] is True
        assert gp["cpp_avx512_vs_numpy_bit_exact"] is True
    assert receipt["all_backends_bit_exact"] is True


def test_silicon_parity_receipt_4_backends() -> None:
    rp = ROOT / "artifacts" / "silicon_parity_receipt.json"
    doc = json.loads(rp.read_text(encoding="utf-8"))
    assert doc["vector_count"] >= 24
    assert doc["all_backends_bit_exact"] is True
    assert doc["backends"]["python_numpy"]["mismatch_count"] == 0
    assert doc["backends"]["cpp20_avx512"]["available"] is True
    assert doc["backends"]["cpp20_avx512"]["mismatch_count"] == 0
    assert doc["backends"]["cuda_sm89_nvrtc"]["available"] is True
    assert doc["backends"]["cuda_sm89_nvrtc"]["mismatch_count"] == 0
    assert doc["backends"]["cuda_sm89_nvrtc"]["local_size_bytes"]["pnq_sm89_voronoi_dequant_gemv"] == 0
    gp = doc["gemv_cross_isa_parity"]
    assert gp["cpp_scalar_vs_numpy_bit_exact"] is True
    assert gp["cpp_avx512_vs_numpy_bit_exact"] is True
    assert gp["sm89_vs_numpy_bit_exact"] is True
    tp = doc["throughput"]
    assert tp["avx512_soa_speedup_vs_scalar"] > 2.0
    assert tp["sm89_speedup_vs_scalar"] > 10.0
    assert tp["bench_avx512_soa_vs_scalar_bit_exact"] is True
    assert tp["bench_sm89_vs_scalar_bit_exact"] is True
    assert doc["ollama_telemetry"]["size_vram_zero"] is True


def test_vendor_pin_formalization_and_comparator() -> None:
    vendor_path = ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    vendor_bytes = vendor_path.read_bytes()
    vendor_sha = hashlib.sha256(vendor_bytes).hexdigest()
    expected_sha = "b0d56d27bb430b7f0c67a993888b2a38a86057e965a201764f13cbce04540623"
    assert vendor_sha == expected_sha
    assert len(vendor_bytes.decode("utf-8").splitlines()) == 2466

    pin = json.loads((ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    assert pin["sha256"] == expected_sha
    assert pin["loc"] == 2466

    fy = yaml.safe_load((ROOT / "formalization.yaml").read_text(encoding="utf-8"))
    assert fy["status"]["lake_dir"] == "lean"
    assert set(fy["status"]["axioms_allowed"]) <= {"propext", "Quot.sound"}

    comp = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    assert comp["schema_version"] == "palomar-comparator-v1"
    assert len(comp["paranoid_kernel_receipt"]["kernels_passed"]) == 5
