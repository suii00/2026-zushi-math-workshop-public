"""Reproduce the finite checks from round 21 and follow-up research, without network access."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CHECKS = (
    "research-round-2/nim-van-eck/odd_total.py",
    "review/diagonal.py",
    "research-round-21/simplicial/check.py",
    "research-round-21/simplicial/positive.py",
    "review/block_squares.py",
    "review/tree_moves.py",
    "review/unicyclic.py",
    "review/apex.py",
    "review/tilted_strip.py",
    "research-round-21/solitaire/count_6.py",
    "research-round-21/solitaire/referee.py",
    "research-round-21/solitaire/clearance.py",
    "lean/edge-loss/check_delivery.py",
    "research-round-21/labeling/check_cuts.py",
    "research-round-21/labeling/check13.py",
    "research-round-21/labeling/verify_gossip.py",
)


def main():
    for name in CHECKS:
        print(f"\n--- {name}", flush=True)
        result = subprocess.run([sys.executable, "-E", "-B", name], cwd=ROOT,
                                capture_output=True, text=True)
        print(result.stdout.rstrip(), flush=True)
        if result.stderr:
            print(result.stderr, file=sys.stderr)
        result.check_returncode()
        if name.endswith("/verify_gossip.py"):
            expected = (ROOT / name).with_suffix(".log").read_text(encoding="utf-8")
            if result.stdout != expected:
                raise SystemExit("output differs from verify_gossip.log")
    print(f"\n{len(CHECKS)} finite checks passed")


if __name__ == "__main__":
    main()
