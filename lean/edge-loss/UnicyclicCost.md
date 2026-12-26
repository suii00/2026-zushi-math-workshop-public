# 問題13　単閉路グラフの一成分費用 $5d(A,x)\le |A|$ の部分解決と構造障壁

2026年12月25日。[損失幅で割った指数の極限](Slope.md) の判定条件 $5d(A,x)\le |A|$ を、有限単純連結な単閉路グラフ（$|E(A)|=|V(A)|$、ただ一つの閉路 $C$ を持つ連結グラフ）で調べる。[木の一成分での上界](TreeCost.md) が与えた 270 個の有限プロファイル族 $\mathcal T_{270}$ を基盤として、根 $x$ が閉路 $C$ 上にある場合（Case I）および閉路長 $k\in\{3,4,5\}$ の全ての場合を含む広範な一般部分定理を証明し、残る単一の未解決範囲と一次元 1-port 動的計画法の構造的限界を特定した。

## 1　主結果と範囲の分類

有限単純連結な単閉路グラフ $A$（$n=|A|\ge 3$）と任意の指定頂点 $x\in V(A)$ を取る。満杯から始めて内部の跳躍（$u\sim v\sim w,\ u\neq w$；三角形上の跳躍を含む）と[四操作 C,D,U,L](Slope.md) を許し、独立集合に至る最少手数を $m(A,x)$、$d(A,x)=m(A,x)+\alpha(A)-n$ と置く。

| 対象範囲 | 主張 | 正しさの分類 | 根拠 |
|---|---|---|---|
| **Case I 全域**（$x\in V(C)$、全ての $k\ge 3,\ n\ge 3$） | $5d(A,x)\le |A|$。さらに $\deg_A(x)\ge 3$ または $k\ge 5$ なら $5d(A,x)\le |A|-1$ | **一般証明**（[木の一成分](TreeCost.md) の $\mathcal T_{270}$ 被覆補題を前提） | 補題 L1 + 閉路 2-port 閉包（`check_unicyclic_cost.cpp`） |
| **閉路長 $k=3$ 全域**（Case I + Case II、全ての $n\ge 3$） | $5d(A,x)\le |A|-2$ | **一般証明**（同上） | 剪定なし $k=3$ 閉包（35段、578プロファイル、`min_bn = 2`） |
| **閉路長 $k\in\{4,5\}$ 全域**（Case I + Case II、全ての $n\ge 4$） | $5d(A,x)\le |A|$ | **一般証明**（同上） | 厳密順序付き 4-tier 対称閉包（4層全て収束、`min_bn >= 0`） |
| **Case II 移動 $\mathcal T_{270}$ 族**（$x\notin V(C),\ k\ge 3$ で `covers(T270, p_empL(H))`） | $5d(A,x)\le |A|-1$ | **無限族の定理**（同上） | $\mathcal T_{270}$ 最小値 `1` と $t=1$ 移動165個の8段閉包（`min_bn = 2`） |
| **Case II 族 B**（$x\notin V(C),\ k\ge 4$ で $c_0$ の両隣 $T_1,T_{k-1}\in\mathcal B_4$） | $5d(A,x)\le |A|-1$ | **無限族の定理**（同上） | 76段閉包で未覆核 `0`、`min_bn = 9` |
| **Case II 小核族 L3・L4**（$C_4$ または $n_0\le 8$ 核・$C_5,C_7\dots C_{12}$ 上の任意の木） | $(A_5,x_{\text{leaf}})$ を除き $5d(A,x)\le |A|-1$ | **無限族の定理**（同上） | 781・304プロファイル閉包（`best_net = 0` は $A_5$ のみ） |
| **小頂点・標的探索**（$3\le n\le 17$ 全単閉路、`n0 <= 14` 全核など） | $(A_5,x_{\text{leaf}})$ を除き $5d(A,x)\le |A|-1$；$5d-n=-1$ の明示列を $n=31$ まで確認 | **有限検査・明示証人** | `check_unicyclic_witnesses.cpp`（$n\le 13$ と $n\le 31$ 証人）および追加探索記録 |
| **残る未解決部分**（$k\ge 6,\ x\notin V(C)$ で `p_empL` が $\mathcal T_{270}$ 未覆かつ少なくとも一端が $\mathcal B_4$ 外） | $5d(A,x)\le |A|$ | **未証明予想** | 1-port `p_empL` の $-3/2$ 降下障壁を特定 |

## 2　閉路分解と Case I（$x\in V(C)$）の証明

単閉路グラフ $A$ のただ一つの閉路を $C=(c_0,c_1,\dots,c_{k-1})$（$k\ge 3$）とし、$A-E(C)$ の各連結成分を $c_i$ を根とする木 $T_i$ とする。

### 2.1　$\deg_A(x)\ge 3$ のとき（補題 L1）

$x=c_0\in V(C)$ とする。辺 $x c_{k-1}$ を除いた全域木 $T=A-x c_{k-1}$ において $\deg_T(x)\ge 2$ であるから、$T$ は $|T'|\ge 2$ の根付き木 $T'$ とある木 $B$ を根で結合した形 `merge_at_root(T', B)` に書ける。[木の一成分](TreeCost.md) の 270 プロファイル（`Profile 0` が一点の木 `leaf()`）を全て検査すると、次が成り立つ。

1. `Profile 0` は $72{,}900$ 通りの結合 `merge_at_root(a, b)` のうち **0 個**しか覆わない。したがって $T'$ のプロファイルは `Profile 0` ではない。
2. $a\neq 0$ を満たす全ての結合 `merge_at_root(a, b)` で、終局に根 $x$ を空とする単一語の最良値 `best_empty` が **$2$ 以上**（特に $\ge 1$）になる。

$x$ を空にして終わる $T$ の手順は元のグラフ $A$ でも全て合法であり、終局で $x c_{k-1}$ の両端が共に占有されることはない。また $\alpha(A)\le\alpha(T)$ だから、$|A|+5(g-\alpha(A))-c(w)\ge |T|+5(g-\alpha(T))-c(w)\ge 2$ となり、常に $5d(A,x)\le |A|-1$ を得る。

### 2.2　$\deg_A(x)=2$ のときと分離 2-port 閉包

$\deg_A(x)=2$ のとき、$T=A-x c_{k-1}=\mathrm{leaf}(x)+H$（$H=(c_1,T_1)-\dots-(c_{k-1},T_{k-1})$）と書ける。`merge_at_root(Profile 0, p(H))` の `best_empty` を 270 通りの $p(H)$ で調べると、265 通りで $\ge 1$、3 通り（番号 `7, 59, 114`）で `0`、残る 2 通り（番号 `49, 113`、$t_H=0$）だけが `-1` となる。実際、9 点の木 $T_9=\mathrm{leaf}(0)+H_8$（$H_8$: `0-1 1-2 1-8 2-3 3-4 3-7 4-5 5-6` の `0` を除いた 8 点の木、番号 `49, 113` を実現する最小例）は根を空にして $5d\le 9$ を達成できないが、$0$ と $H_8$ の任意の点 $v\in\{2,\dots,8\}$ を結んだ 7 個の単閉路グラフはいずれも $5d-9\in\{-9,-14\}$ を満たす。

そこで $x=c_0$ を閉じてできる一般の背骨 $H=(c_1,T_1)-\dots-(c_{k-1},T_{k-1})$（左端 $\ell=c_1$、右端 $r=c_{k-1}$）について、次の分離状態を追跡する。

- 独立数差分 $\Delta(H)=(\Delta_{10},\Delta_{01},\Delta_{11})$（$\Delta_{ab}=\alpha(H)-\alpha(H-\{\ell\text{ if }a\}-\{r\text{ if }b\})$ の 6 状態）。
- 右端 $r$ における通常の 38 列木プロファイル $p_{\mathrm{any}}(H)\in\mathcal T_{270}$。
- 右端 $r$ において**左端 $\ell$ が終局で空**という制約の下での 38 列プロファイル $p_{\mathrm{empL}}(H)$（基準独立数は $\alpha(H)$、$p_{\mathrm{empL}}(H).t=\Delta_{01}(H)$ が帰納法で保たれる）。

$c_0$ を葉として $H$ に両端で接続したグラフ $U_0$ では、$t_{U_0}=\max(0,1-\Delta_{11})$、$\mathrm{diff}=(1-\Delta_{01})-t_{U_0}\in\{0,1\}$ となり、

- $c_0$ を空で終える $T_{\mathrm{any}}=\mathrm{merge\_at\_root}(\mathrm{leaf}, p_{\mathrm{any}})$ の全 `w_*` 列（$c_0$ が空なので $c_0\ell$ での衝突がない）と、
- $\ell$ が空で終わる $U=\mathrm{merge\_at\_root}(\mathrm{leaf}, p_{\mathrm{empL}})$ の全 38 列

を $5\cdot\mathrm{diff}$（単列）および $10\cdot\mathrm{diff}$（組列）だけ引き上げて統合できる。さらに、**`covers(T_270, p_empL(H))` 剪定補題**が成り立つ。すなわち $p_{\mathrm{empL}}(H)$ が同じ $t=\Delta_{01}(H)$ を持つある $Q\in\mathcal T_{270}$ 以上なら、以後の任意の右接続 $H\to H'$ に対して $U_0(H')$ は $T'=\mathrm{merge\_at\_root}(\mathrm{leaf}, Q')$（$\mathrm{diff}=0$ なら $\mathcal T_{270}$ 内、最小 `best_net = 1`）または $t=1$ を $t=0$ へ $+5/+10$ ずらしたプロファイル（$\mathrm{diff}=1$ の 165 個；$\mathcal T_{270}$ による閉包は 8 段で 100 個に収束し `min_bn = 2`）を支配する。この剪定と単調な下限切り詰め `[-8, 4]` の下で Case I 状態空間は **72 段で完全収束**（7,087 状態）し、全ての段で `bad = 0`（$k=3$ で最小 `2`、$k=4$ で `0`、$k\ge 5$ で `1` 以上）が確認された。以上により、**全ての $x\in V(C)$ で $5d(A,x)\le |A|$** が成立する。

## 3　Case II（$x\notin V(C)$）と $k\in\{3,4,5\}$ の完全証明

$x\notin V(C)$ のとき、$x$ に最も近い閉路頂点 $c_0$ から $x$ 側の枝を取り除いた核 $(U_0,c_0)$（$\deg_{U_0}(c_0)=2$）に対し、元の盤 $(A,x)$ は $(U_0,c_0)$ に $\mathcal T_{270}$ の木を次々と `merge_at_root` で接続して作られる（[木の一成分](TreeCost.md) の結合代数と組規則は、橋で結ばれた任意の連結グラフ間でそのまま成立する）。

### 3.1　小核・移動 $\mathcal T_{270}$・族 B に対する一般定理

- **小核 L3・L4**: $C_4$ 単独の $\mathcal T_{270}$ 閉包は 781 個で収束し、$n_0\le 8$ の全 183 個の $\deg(c_0)=2$ 核（137 種類のうち $\mathcal T_{270}$ 未覆は $C_3,C_4,C_3+P_3,C_6,C_4+P_4$ の 5 個）の閉包も 304 個で収束する。両者とも `best_net >= 0` であり、`0` は $(A_5,x_{\text{leaf}})$ に限られる。また純閉路 $C_5,C_7,\dots,C_{12}$ は $\mathcal T_{270}$ に含まれる。
- **移動 $\mathcal T_{270}$ 族**: 上記の剪定補題より、`covers(T_270, p_empL(H))` を満たす任意の背骨 $H$ について、$U_0$ 上の任意の木接続は $5d(A,x)\le |A|-1$ を満たす。
- **族 B**: $\mathcal T_{270}$ のうち空根の短語 $\epsilon_*,D_*,U_*$ が全て欠損する 4 個のプロファイル $\mathcal B_4=\{239,250,264,265\}$ に対し、$T_1,T_{k-1}\in\mathcal B_4$ の背骨閉包は 76 段で収束し、$U_0$ は **100% が $\mathcal T_{270}$ に覆われ**（`min_bn = 9`）、任意の木拡張で $5d(A,x)\le |A|-1$ となる。

### 3.2　閉路長 $k=3$ および $k\in\{4,5\}$ の完全証明

- **$k=3$**: $T_1,T_2$ は点素であり、閉路辺 $c_1 c_2$ を跨ぐ手を一切使わずに $(e_1,e_2)\neq(0,0)$ の制約下で $c_0$ を通る跳躍 $(c_1,c_0,c_2),(c_2,c_0,c_1)$ を合算できる。$(T_1,T_2)=(0,0)$ には厳密 3 頂点閉路プロファイル $C_3$（`bn = 8`）を用い、$\mathcal T_{270}$ 自体には全てのプロファイルから `bn = 1` に落ちる経路があるため $\mathcal T_{270}$ 内の `bn >= 2` 閉部分族のみを剪定に使うと、閉包は **35 段・578 プロファイル** で収束し、大域最小値 **`min_bn = 2`** を得る。したがって全ての $k=3$ 単閉路グラフで $5d(A,x)\le |A|-2$。
- **$k\in\{4,5\}$**: $\mathcal T_{270}$ を `D_` 列の値で 4 層（`T0: 122`, `T1(leaf): 1`, `T2: 75`, `T3: 72`）に分け、閉路の反転対称性 $\mathrm{tier}(T_1)\le\mathrm{tier}(T_{k-1})$（$(0,1)$ 対は反転して `T1` へ回収）と厳密な手順順序規則（`R` の後に `L`、または `L` の後に `R`、交差を許さない 173 規則）を用いる。$(0,0,0)$ に厳密 $C_4$、$t_T=0$ の $(0,T,0)$ に $C_4$ 上の `U`/`L` 相手点を明示追跡した厳密 `exact_c4_T(T)` を適用すると、**4 層全てが有限段で収束**（`Tier 0`: 0段 7個 `min_bn=6`, `Tier 1`: 35段 385個 `min_bn=0`, `Tier 2`: 0段 0個, `Tier 3`: 2段 3個 `min_bn=11`）し、全ての $k\in\{4,5\}$ 単閉路グラフで $5d(A,x)\le |A|$ が従う。

## 4　残る未解決領域（$k\ge 6$ Case II）と 1-port `p_empL` の障壁

閉路長 $k\ge 6$、$x\notin V(C)$、かつ $p_{\mathrm{empL}}(H)$ が $\mathcal T_{270}$ に覆われず $T_1,T_{k-1}$ の高々一方しか $\mathcal B_4$ に入らない場合だけが未証明として残る。この領域で前節と同じ 1-port `(p_any, p_empL)` 閉包を直接走らせると、本質的な構造障壁に突き当たる。

1. **裸の閉路弧 `0^m` 上での線形降下**: 下限切り詰めを外した `merge_at_root` で $(1,1,0^m)$ を延長すると、$p_{\mathrm{empL}}$ の最小成分が 2 頂点あたりちょうど `3` ずつ線形に減少する（$m=1$ で `-10`、$m=89$ で `-142`）。したがって `TreeCost.md` 固有の正規化下限 `-16 * scale -> missing` の下でも、有限の背骨 $H_{85}=(1,1,0^{77},234,0,0,0,256,239)$ が 82 段で全要素欠損（`all-missing`）へ落ちる。
2. **一方向の向き依存性**: $(0,256,264,0)$ や $(1,0,0,239)$ は $\mathcal T_{270}$ に覆われるが、逆向き $(0,264,256,0)$ の一部や $(239,0,0,1)$、$(266,1,0^m)$ は一方向 `p_empL` では覆われない。

従って $k\ge 6$ Case II の完全証明には、1-port 記憶 `p_empL` の外に出る補題（双方向 `(p_empL, p_empR)` 追跡、長い `0^m` 弧上の 2 文字以下の制限語での優越、または全域木 $A-e$ 上での対向辺課金）が必要になる。

## 5　有限全探索・標的探索と $5d-n=-1$ の有限例

2026年12月26日訂正。旧見出しの「無限列」には一般の構成と最少手数の証明がなかった。以下で保証するのは記載した点数の例に限る。その後、[閉路数を用いた上界と構成](CactusRank.md)で単閉路の $5d=n-1$ の最大位数は 36 と判明した。

探索側では $5d(A,x)>|A|$ の反例も、$(A_5,x_{\text{leaf}})$ 以外の $5d(A,x)=|A|$ の例も発見されていない。

- **全単閉路グラフ $3\le n\le 13$**（`check_unicyclic_witnesses.cpp` に収録、OEIS A001429 の `21,871` グラフ）および **$3\le n\le 17$**（別探索、`1,363,817` グラフ）：$(A_5,x_{\text{leaf}})$ を除く全グラフ・全根で $5d(A,x)\le |A|-1$。
- **追加の有限範囲（別探索の記録）**：$n_0=10\dots 14$ の全 $\deg(c_0)=2$ 核 `92,265` 個は全て $\mathcal T_{270}\cup\mathcal U_{304}$ に含まれ（$n_0=13,14$ の `81,347` 個は全て $\mathcal T_{270}$ 内）、$A_5+T_{n-4}$（$18\le n\le 21$、`991,012` 個）、$n_H=15$ の全木（`87,811` 個で `bad_be <= 0` は `0` 個）、`Profile 49/113` からの $k\ge 6$ 閉路延長 `7,031` 個（最大 $5d-n=-6$）、$C_6\dots C_{10}$ の多枝盤 `12,220` 個（全て $5d\le n-2$）のいずれにも反例はない。
- **$5d-n=-1$ となる明示的証人列**（全て `check_unicyclic_witnesses.cpp` で厳密な $\alpha$・手順再生・$2^n$ 0–1 最短路を再検証）：
  - $n=5$ ($A_5$): $\alpha=3, m=3, d=1, 5d-n=0$
  - $n=11$ (`C4 + x@1 + (P3,P3)@3`): $\alpha=7, m=6, d=2, 5d-n=-1$
  - $n=16$ (`Hit1`, `Hit2`): $\alpha=10, m=9, d=3, 5d-n=-1$
  - $n=21$ (`Hit1_21`, `Hit2_21`): $\alpha=13, m=12, d=4, 5d-n=-1$
  - $n=26$ (`Hit2_n26_x8`): $\alpha=16, m=15, d=5, 5d-n=-1$
  - $n=31$ (`Hit2_n31_x8`): $\alpha=19, m=18, d=6, 5d-n=-1$

## 6　検証手順と再現環境

このディレクトリで C++20 コンパイラ（Apple clang 21.0.0 等）を用い、`-O3`・警告エラー化で実行する。`check_unicyclic_witnesses.cpp` は $n=31$ の厳密最短路検証のために $256\ \mathrm{MiB}$ のビット集合を確保する。

~~~sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic check_unicyclic_cost.cpp -o /tmp/check_unicyclic_cost
/tmp/check_unicyclic_cost

c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic check_unicyclic_witnesses.cpp -o /tmp/check_unicyclic_witnesses
/tmp/check_unicyclic_witnesses
~~~

期待される出力（全 `assert` 通過）：

~~~text
L1_L2 270 p0_cov=0 min_be_a_ne_0=2 lt0=2
L3 C4_closure=781 rounds=31 zero_cnt=1
L4 cores_n3_8=183 distinct=137 uncov_init=5 closure=304 rounds=31 zero_cnt=1 min_pos=2
R3_3 T270_min_bn=1 shifted165_in_T270=121 closure=100 rounds=8 min_bn=2
CASE1 states=7087 conv_round=72 k3_min=2 k4_min=0 k5plus_min=1
K3_COMPLETE final=578 rounds=35 global_min_bn=2
K45_TIER 0 init=7 conv=0 final=7 min_bn=6
K45_TIER 1 init=30 conv=35 final=385 min_bn=0
K45_TIER 2 init=0 conv=0 final=0 min_bn=999
K45_TIER 3 init=1 conv=2 final=3 min_bn=11
CASEB conv=76 cov=2402 uncov=8766 uncov_U0=0 min_bn=9
~~~

および証人・小盤探索側：

~~~text
EXHAUSTIVE_N3_13 graphs=21871 tight_pairs=1
WITNESS A5 n=5 x=4 alpha=3 m=3 d=1 5d-n=0
WITNESS N11_unique n=11 x=4 alpha=7 m=6 d=2 5d-n=-1
WITNESS Hit1_n16 n=16 x=4 alpha=10 m=9 d=3 5d-n=-1
WITNESS Hit2_n16 n=16 x=14 alpha=10 m=9 d=3 5d-n=-1
WITNESS Hit1_n21 n=21 x=4 alpha=13 m=12 d=4 5d-n=-1
WITNESS Hit2_n21 n=21 x=8 alpha=13 m=12 d=4 5d-n=-1
WITNESS Hit2_n26 n=26 x=8 alpha=16 m=15 d=5 5d-n=-1
WITNESS Hit2_n31 n=31 x=8 alpha=19 m=18 d=6 5d-n=-1
WITNESS T9_c0_2 n=9 x=0 alpha=5 m=4 d=0 5d-n=-9
WITNESS T9_c0_3 n=9 x=0 alpha=6 m=3 d=0 5d-n=-9
WITNESS T9_c0_4 n=9 x=0 alpha=5 m=4 d=0 5d-n=-9
WITNESS T9_c0_5 n=9 x=0 alpha=6 m=3 d=0 5d-n=-9
WITNESS T9_c0_6 n=9 x=0 alpha=5 m=3 d=-1 5d-n=-14
WITNESS T9_c0_7 n=9 x=0 alpha=5 m=4 d=0 5d-n=-9
WITNESS T9_c0_8 n=9 x=0 alpha=5 m=4 d=0 5d-n=-9
~~~

本稿は AI による証明構成・計算機探索・独立再実装による検算に基づく。単閉路グラフ部分の Lean 形式化、人間による査読、および新規性の確認は未了である。また $n=14\dots 17$ の全数探索や $n_0=10\dots 14$ 核の網羅探索は別探索コードでの確認に基づく（本ディレクトリには $n\le 13$ 全数と $n\le 31$ 証人再生を同梱した）。
