# Recomputation of #2

このディレクトリで `python3 -E -B 2-recompute.py` を実行すると、[保存した出力](2-recompute.out)を再現できる。証明とは別に、原始元を「生成する剰余の個数」で直接定義した。

Output:

```
primitive elements: [2, 6, 7, 8]
N(2) = N(9) = [3, 8]
forced cycle: 2-3-9-8-2
DFS Hamilton-cycle count: 0 calls: 78
ALL CHECKS PASSED
```

原始元の候補1〜10と N(2)=N(9) は[手計算の記録](2-read.md)でも別に検算した。DFS は頂点1を固定し、N の対称辺を使い、閉路の最後の辺も判定した。78回の DFS 呼び出しで Hamilton 閉路は0個だった。証明の中核は強制4閉路である。
