#!/usr/bin/env python3
"""Read-only standard-library replay of the finite Rates checks.

This verifies the submitted packet's hashes and runs exact finite checks.
It does not prove the infinite classification, entropy, or novelty claims.
Lean compilation is configured separately under Proof in certxiv.json.
Technical work: ChatGPT/Codex under Willy Nilsson's direction.
"""
from pathlib import Path
import hashlib
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    manifest = ROOT / "SHA256SUMS"
    if not manifest.is_file():
        raise SystemExit("Missing SHA256SUMS")
    verified = 0
    for row in manifest.read_text(encoding="utf-8").splitlines():
        digest, relative = row.split("  ", 1)
        path = (ROOT / relative).resolve()
        if not path.is_relative_to(ROOT) or not path.is_file():
            raise SystemExit("Invalid manifest entry: " + relative)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit("SHA-256 mismatch: " + relative)
        verified += 1
    print("Packet SHA-256 checks passed:", verified, "files", flush=True)

    for name in ("verify", "stress", "blocks", "generation"):
        script = ROOT / "Checks" / (name + ".py")
        result = subprocess.run(
            [sys.executable, "-I", "-S", "-B", str(script)],
            cwd=ROOT, text=True, capture_output=True, timeout=120,
        )
        print("\nFinite check:", name, flush=True)
        print(result.stdout, end="", flush=True)
        if result.stderr:
            print(result.stderr, file=sys.stderr, end="", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        expected = ROOT / "Evidence" / (name + ".log")
        if result.stdout != expected.read_text(encoding="utf-8"):
            raise SystemExit("Output differs from audited transcript: " + name)

    screen = subprocess.run(
        [sys.executable, "-I", "-S", "-B", str(ROOT / "Proof" / "check.py")],
        cwd=ROOT, text=True, capture_output=True, timeout=30,
    )
    print("\nLean source and pin screen (not a kernel replay):", flush=True)
    print(screen.stdout, end="", flush=True)
    if screen.stderr:
        print(screen.stderr, file=sys.stderr, end="", flush=True)
    if screen.returncode:
        raise SystemExit(screen.returncode)
    print("PASS: four exact finite programs and the supplementary source screen.")
    print("Headline infinite theorems remain written proofs; see CLAIMS.md.")


if __name__ == "__main__":
    main()
