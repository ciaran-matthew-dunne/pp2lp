#!/usr/bin/env python3
"""Type-reconstruction coverage harness (MIGRATION.md 0.3).

Runs `main.exe recon` over every .replay in each suite and tallies the goals by
outcome: Typed (every free var got a Set code) vs Unsupported (by reason) vs
extract-error (tree-build/parse failed before reconstruction even ran).  The
typed-encoding has NO universal domain, so "Unsupported" is the honest count of
goals the current reconstruction can't type — its reasons name the constructs
(the Phase 4.C set-theoretic crux) that gate further coverage.

Usage:
  python3 lp/bench/recon_coverage.py [--bench-root DIR] [--exe PATH] [--top N]

--bench-root defaults to lp/bench.  This fresh worktree only generates `og`;
point --bench-root at a worktree that has the full corpus to measure all suites,
e.g. --bench-root /home/ciaran/prog/pp2lp/lp/bench
"""
import argparse, collections, pathlib, subprocess, sys

SUITES = ["og", "prv", "claude", "apero"]


def tally(exe, sdir, timeout):
    typed, errors = 0, 0
    reasons = collections.Counter()
    replays = sorted(sdir.rglob("*.replay"))
    for r in replays:
        try:
            p = subprocess.run([exe, "recon", str(r)],
                               capture_output=True, text=True, timeout=timeout)
            out = p.stdout.strip()
        except subprocess.TimeoutExpired:
            out = ""
        if out.startswith("Typed"):
            typed += 1
        elif out.startswith("Unsupported:"):
            reasons[out[len("Unsupported:"):].strip()] += 1
        else:
            errors += 1
    return len(replays), typed, reasons, errors


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bench-root", default="lp/bench")
    ap.add_argument("--exe", default="ocaml/_build/default/bin/main.exe")
    ap.add_argument("--top", type=int, default=6)
    ap.add_argument("--timeout", type=float, default=20.0)
    args = ap.parse_args()

    exe = str(pathlib.Path(args.exe).resolve())
    root = pathlib.Path(args.bench_root)
    print(f"exe={exe}\nbench-root={root}\n")
    print(f"{'suite':8} {'goals':>6} {'typed':>6} {'unsup':>6} {'err':>5}  top reasons")
    for suite in SUITES:
        sdir = root / suite
        if not sdir.is_dir():
            print(f"{suite:8} {'(absent)':>6}")
            continue
        total, typed, reasons, errors = tally(exe, sdir, args.timeout)
        if total == 0:
            print(f"{suite:8} {0:>6}  (no replays generated here)")
            continue
        unsup = sum(reasons.values())
        top = "; ".join(f"{r} ×{n}" for r, n in reasons.most_common(args.top))
        pct = 100.0 * typed / total
        print(f"{suite:8} {total:>6} {typed:>6} {unsup:>6} {errors:>5}  {top}")
        print(f"{'':8} {'':>6} ({pct:.0f}% typed)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
