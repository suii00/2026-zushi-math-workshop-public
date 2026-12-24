# 第10巡　組合せ・幾何（問題13・14・15・16）

| 問題 | 第10巡の検証内容と結果 | コード・ログ |
|---|---|---|
| 13 Fool's Solitaire | 深さ1・2・3の腕を混ぜた木を小規模BFS（18＋8種）と一般構成（1,966本）で検証。$m_1\ge 1, L=3$ では根占有不能例が存在し、深さ2単独（$m_3=0$）では根占有駒数が $L=3$ で4、$L=4$ で5で頭打ちとなる限界を特定。一方 $m_3\ge 1$ で $P+\lceil L/2\rceil \ge m_2+m_3$ なら深さ2・3混在の全 1,966 木で合法手により根占有かつ $\lceil\alpha/2\rceil$ 以上を達成。 | [mixed_arms13.py](mixed_arms13.py) ・ [mixed_verify13.py](mixed_verify13.py) ・ [mixed_construct13.py](mixed_construct13.py) ・ [mixed_construct13.log](mixed_construct13.log) |
| 14 Good edge-labeling | 第9巡で局所順序固定下に失敗した全3配置 `(4,2,+1)`, `(4,4,-1)`, `(3,3,+1)` について最小変更数を探索し、いずれも片側パッチ `L` の **1回の互換（`k=1` transposition）** のみで良い辺順序が存在することを構成（それぞれ `(1,2)<->(2,3)` スパン5、同、`(1,2)<->(0,1)` スパン19）。`good()` と独立DFSの双方で全始点増加道を検証。 | [flip14.py](flip14.py) ・ [flip14.log](flip14.log) |
| 15 平衡直線 | 21点配置の18本の3点以上共線条件の厳密 $\mathbb{Q}$ ヤコビアン階数が **24**（42座標から射影変換8を引いた非射影自由度 **10**）であることを証明。単一点移動と3個の次数1点 `(0,15,19)` の同時有限変形（64配置）を検査し、差2以上を保つ27変形はすべて18直線・76外部交点・15強制点集合 $U$ をそのまま保存し、差3以上は0件であることを確認。 | [deform15.py](deform15.py) ・ [deform15_finite.py](deform15_finite.py) ・ [deform15_check76.py](deform15_check76.py) ・ [deform15_check76.log](deform15_check76.log) |
| 16 立方体と正四面体 | 面積6正四面体格子 $s^2=2\sqrt{3}$ と白川図4帯モデルの面積保存恒等式 $|\det(V,W)|=3$ を結び、$N=1$ の厳密正三角形解 $x=\sqrt{2\sqrt{3}-9/4}$ と $N=3$ 解を特定。さらにこの無理数傾き（近似 $10^{-8}$）で有限円板切断 `clip` の連結性（$\chi=1$, 連結成分1）が保たれることを確認し、真の障害が「キャップ自体の半回転中心の無理数シフトと4回回転対称タイル化」にあることを分離した。 | [irrational16.py](irrational16.py) ・ [irrational16_cut.py](irrational16_cut.py) ・ [irrational16.log](irrational16.log) ・ [irrational16_cut.log](irrational16_cut.log) |

## 再現コマンド

```sh
python3 -B research-round-10-nov29/geometry/mixed_construct13.py
python3 -B research-round-10-nov29/geometry/flip14.py
python3 -B research-round-10-nov29/geometry/deform15.py
python3 -B research-round-10-nov29/geometry/deform15_check76.py
python3 -B research-round-10-nov29/geometry/irrational16_cut.py
```
