"""Drop-in CLI for PolarNestQuant v1.0.0."""

from __future__ import annotations

import argparse
import json
import pathlib
import sys

import numpy as np

from polarnestquant.e8_voronoi import decode_2e8_scaled, is_2e8, mul_g, voronoi_decode, voronoi_encode
from polarnestquant.polar_constr_d import G_E8_EXACT, G_Z_EXACT, check_nsm_hierarchy


def _cmd_info(_args: argparse.Namespace) -> int:
    payload = {
        "package": "polarnestquant",
        "version": "1.0.0",
        "nsm_e8_exact": f"{G_E8_EXACT.numerator}/{G_E8_EXACT.denominator}",
        "nsm_z_exact": f"{G_Z_EXACT.numerator}/{G_Z_EXACT.denominator}",
        "nsm_hierarchy_verified": check_nsm_hierarchy(),
    }
    print(json.dumps(payload, indent=2))
    return 0


def _cmd_demo(args: argparse.Namespace) -> int:
    rng = np.random.default_rng(args.seed)
    v = [int(x) for x in rng.integers(-2, 3, size=8)]
    x = mul_g(v)
    code = voronoi_encode(args.q, v)
    x_hat = voronoi_decode(args.q, code)
    y_scaled = [int(2 * xi + int(rng.integers(-1, 2))) for xi in x]
    decoded = decode_2e8_scaled(2, y_scaled)
    out = {
        "v": v,
        "x_2e8": x,
        "is_2e8": is_2e8(x),
        "q": args.q,
        "voronoi_code": code,
        "voronoi_decoded": x_hat,
        "overload": x_hat != x,
        "conway_sloane_y_s2": y_scaled,
        "conway_sloane_decoded": decoded,
    }
    print(json.dumps(out, indent=2))
    return 0


def _cmd_verify_golden(args: argparse.Namespace) -> int:
    from polarnestquant.silicon import verify_golden_vectors

    gv_path = pathlib.Path(args.golden)
    receipt = verify_golden_vectors(gv_path, enable_gpu=args.gpu)
    print(json.dumps(receipt, indent=2))
    return 0 if receipt["all_backends_bit_exact"] else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="polarnestquant", description="PolarNestQuant v1.0.0 CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_info = sub.add_parser("info", help="Print exact lattice quantizer constants")
    p_info.set_defaults(func=_cmd_info)

    p_demo = sub.add_parser("demo", help="Run a deterministic 2E_8 Voronoi + Conway-Sloane demo")
    p_demo.add_argument("--q", type=int, default=4)
    p_demo.add_argument("--seed", type=int, default=0)
    p_demo.set_defaults(func=_cmd_demo)

    p_gv = sub.add_parser("verify-golden", help="Verify bit-exact parity against Lean golden vectors")
    p_gv.add_argument("--golden", default="artifacts/golden_vectors.json")
    p_gv.add_argument("--gpu", action="store_true", help="Enable RTX sm_89 NVRTC verification")
    p_gv.set_defaults(func=_cmd_verify_golden)

    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
