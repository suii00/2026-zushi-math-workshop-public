"""Analyze Round-9 width-33 certificates (33a, 33b) vs width-32 (32a) per cut vertex and queue length."""
import gzip
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-9/words"))
from pack_cuts import unpack  # noqa: E402


def summarize_text(lines, label):
    header = lines[0].split()
    k, n = int(header[1]), int(header[2])
    idx = 1
    per_cut = {}
    lengths = Counter()
    while idx < len(lines):
        v, cnt = map(int, lines[idx].split())
        idx += 1
        per_cut[v] = cnt
        for j in range(cnt):
            val = int(lines[idx + j], 16)
            qlen = (val.bit_length() - 1) // 2
            lengths[qlen] += 1
        idx += cnt
    top = sorted(per_cut.items(), key=lambda kv: -kv[1])[:10]
    print(f"=== {label} (k={k}, n={n}, cuts={len(per_cut)}, total={sum(per_cut.values()):,}) ===")
    print("Top 10 cut vertices:", top)
    print("Length histogram:", [(l, lengths[l]) for l in sorted(lengths)])
    return per_cut, lengths


def main():
    tmp_dir = Path("/tmp/w33_diag")
    tmp_dir.mkdir(exist_ok=True)

    # 32a
    with gzip.open(ROOT / "research-round-7/words/32a.txt.gz", "rt") as f:
        lines32a = f.read().splitlines()
    c32a, _ = summarize_text(lines32a, "32a (phi_1, width 32)")

    # 33a
    p33a = tmp_dir / "33a.txt"
    unpack(ROOT / "research-round-9/words/33a.delta.gz", p33a)
    lines33a = p33a.read_text().splitlines()
    c33a, _ = summarize_text(lines33a, "33a (phi_1, width 33)")

    # 33b
    p33b = tmp_dir / "33b.txt"
    unpack(ROOT / "research-round-9/words/33b.delta.gz", p33b)
    lines33b = p33b.read_text().splitlines()
    c33b, _ = summarize_text(lines33b, "33b (phi_2, width 33)")

    # Growth ratios per cut vertex on phi_1
    ratios = sorted(((c33a[v] / c32a[v], v, c32a[v], c33a[v]) for v in c33a), reverse=True)
    print("Top 10 growth ratios 33a/32a:", [(round(r, 2), v, a, b) for r, v, a, b in ratios[:10]])


if __name__ == "__main__":
    main()
