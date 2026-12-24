# 問題14関連　good edge-labelling を持つグラフの最大辺数は f(10)=16

2026-12-02。組版済みの1ページは [handoff.pdf](handoff.pdf)（原稿 [handoff.html](handoff.html)、図 [graph.svg](graph.svg)）。

**原典と主張。** Mehrabian–Mitsche–Prałat（SIAM J. Discrete Math. 27 (2013)、arXiv:1211.2641）は、good edge-labelling を持つ n 頂点グラフの最大辺数 f(n) と、0..n−1 の二進表示の 1 の総数 b(n) について Theorem 1 で b(n) ≤ f(n) ≤ (n/2)log₂n を示し、§3 で “in fact f(n) = b(n)?” と問う。本稿は f(10)=16>15=b(10)、さらに f(10·2^k) ≥ b(10·2^k)+2^k を示し、この問いに否定的に答える。問題14の本体（最短閉路長5以上の平面グラフ）は未解決のまま。

**グラフ。** 頂点 0..9、辺:ラベルは `48:0 27:1 15:2 39:3 06:4 09:5 19:6 26:7 47:8 17:9 58:10 38:11 28:12 05:13 36:14 49:15`。

**証明の要点。** ラベル 0〜4 の5辺は完全マッチング M で、どの閉路でも局所的極小になる。M を含まない閉路は四角形2個、M を1本だけ含む閉路は12本で、どれも2本目の局所的極小を持つ（表は PDF）。全閉路が局所的極小を2本以上持てば good（補題、PDF に証明）。上界は原典 Theorem 1 の 5·log₂10<16.61。無限族は「good グラフの複製2個を完全マッチングでつなぎ、新しい辺に最大のラベルを付ける」構成で f(2n) ≥ 2f(n)+n、一方 b(2n)=2b(n)+n。

**検証と再現。** `python3 check14_f10.py`（定義どおり：増加単純道86本、各順序対に高々1本）、`python3 check14_structure.py`（全85閉路の局所的極小、M の本数別の内訳 2/12/36/27/6/2、20頂点42辺・40頂点104辺の倍化グラフの good 性）。グラフは Open Math OS `2026-math-workshop` のチャット「脇の問い発掘 13〜16 グラフ・幾何（Kimi）」（siege-workflow、Kimi K3.1 Pro、Ultramath）が見つけた。取得した成果物は [../os-results/side-questions-graphs-geometry/](../os-results/side-questions-graphs-geometry/)。証明と検算は手元で独立にやり直した。

**残る問い。** f(n)>b(n) となる最小の n（n≤9 の f(n) は未決定）。f(n)−b(n) の増大度。既報性は [MMP13] の被引用（Semantic Scholar）、OEIS、関連検索語の範囲で未見。Google Scholar・MathSciNet・zbMATH の被引用一覧は未確認。[BFT] は zbMATH 上では arXiv:1109.1125 のプレプリント記録のみ（2026-12-02 照会）で、補題は本文で直接証明している。zbMATH の題名・キーワード照会（good edge-label(l)ing(s)、unique-path label(l)ing(s)）は7記録で、要約を取得できた3件に小さい n の厳密値や b(n) の非最適性の記述はない。
