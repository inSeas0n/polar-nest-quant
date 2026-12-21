"""Dual-TCB accounting, Zero-PII static + git-log hygiene, and Lean axiom wall tests."""

from __future__ import annotations

import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[1]

# Build forbidden pattern pieces dynamically so this test file contains zero literal hits.
FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("bare_username", re.compile(r"\bj" + r"dend\b", re.IGNORECASE)),
    ("local_drive_root", re.compile(r"C:\\Anti" + r"gravity", re.IGNORECASE)),
    ("local_users_dir", re.compile(r"C:\\Us" + r"ers\\", re.IGNORECASE)),
    ("internal_rag_name", re.compile(r"\bH" + r"ippo\b", re.IGNORECASE)),
    ("internal_evolve_name", re.compile(r"Agent" + r"Evolve", re.IGNORECASE)),
)

TEXT_EXTENSIONS = {
    ".lean", ".toml", ".json", ".yaml", ".yml", ".py", ".cpp", ".cu", ".h",
    ".md", ".txt", ".cff", ".gitattributes", ".gitignore", ".sha256",
}


def _count_nonempty_lines(path: pathlib.Path) -> int:
    return sum(1 for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip())


def test_dual_tcb_owned_ratio_under_5pct() -> None:
    """Verify Tier-1 Challenge.lean <= 5.0% of owned LOC (excluding vendored ConstellationCoreSingle)."""
    challenge_loc = _count_nonempty_lines(ROOT / "lean" / "Challenge.lean")
    owned_paths: list[pathlib.Path] = []
    for sub in ("lean", "src", "native", "scripts", "tests"):
        base = ROOT / sub
        if not base.exists():
            continue
        for p in base.rglob("*"):
            if not p.is_file():
                continue
            rel = p.relative_to(ROOT).as_posix()
            if ".lake/" in rel or "native/build/" in rel or "__pycache__/" in rel:
                continue
            if rel == "lean/Vendor/ConstellationCoreSingle.lean":
                continue
            if p.suffix in {".lean", ".py", ".cpp", ".cu"}:
                owned_paths.append(p)
    total_owned_loc = sum(_count_nonempty_lines(p) for p in owned_paths)
    ratio = challenge_loc / max(1, total_owned_loc)
    assert total_owned_loc >= 2500
    assert ratio <= 0.05, f"Dual-TCB ratio {ratio:.4f} exceeds 5.0% ({challenge_loc}/{total_owned_loc})"


def _strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def test_lean_theorem_count_and_lexical_hygiene() -> None:
    """Confirm >= 64 theorems across 4 owned Lean modules and zero forbidden tokens in code."""
    modules = [
        ROOT / "lean" / "PolarNestQuant" / "E8Voronoi.lean",
        ROOT / "lean" / "PolarNestQuant" / "QALDLQ.lean",
        ROOT / "lean" / "PolarNestQuant" / "PolarConstrD.lean",
        ROOT / "lean" / "PolarNestQuant" / "QuantGoodness.lean",
    ]
    thm_re = re.compile(r"^\s*(?:theorem|lemma)\s+[A-Za-z0-9_']+", re.MULTILINE)
    forbidden_lean = (
        r"\bsorry\b",
        r"\baxiom\b",
        r"\bnative_decide\b",
        r"Classical\.choice",
        r"Lean\.ofReduceBool",
        r"Lean\.trustCompiler",
        r"import\s+Mathlib",
    )
    total_thms = 0
    for mod in modules:
        code = _strip_lean_comments(mod.read_text(encoding="utf-8"))
        cnt = len(thm_re.findall(code))
        total_thms += cnt
        for pat in forbidden_lean:
            assert not re.search(pat, code), f"Forbidden Lean token /{pat}/ in {mod.name}"
    assert total_thms >= 64, f"Expected >= 64 owned theorems, got {total_thms}"

    neg_files = sorted((ROOT / "lean" / "neg").glob("neg_*.lean"))
    assert len(neg_files) >= 10


def test_zero_pii_working_tree() -> None:
    """Scan all owned text files for forbidden local paths / usernames while preserving email."""
    hits: list[str] = []
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT).as_posix()
        if (
            rel.startswith(".git/")
            or "/.lake/" in f"/{rel}"
            or rel.startswith("native/build/")
            or "__pycache__/" in rel
            or rel.startswith(".pytest_cache/")
            or rel.startswith(".ruff_cache/")
        ):
            continue
        if p.suffix.lower() not in TEXT_EXTENSIONS and p.name not in {"LICENSE", "SHA256SUMS.txt"}:
            continue
        text = p.read_text(encoding="utf-8", errors="ignore")
        for label, pat in FORBIDDEN_PATTERNS:
            m = pat.search(text)
            if m:
                hits.append(f"{rel} [{label}]: {m.group(0)!r}")
    assert not hits, f"Zero-PII violations in working tree: {hits}"


def test_zero_pii_git_history() -> None:
    """Scan full `git log --all -p` if commits exist."""
    if not (ROOT / ".git").exists():
        return
    rev = subprocess.run(
        ["git", "rev-list", "--all", "--count"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if rev.returncode != 0 or rev.stdout.strip() in {"", "0"}:
        return
    log = subprocess.run(
        ["git", "log", "--all", "-p"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="ignore",
        check=True,
    )
    hits: list[str] = []
    for label, pat in FORBIDDEN_PATTERNS:
        m = pat.search(log.stdout)
        if m:
            hits.append(f"git-log [{label}]: {m.group(0)!r}")
    assert not hits, f"Zero-PII violations in git history: {hits}"
