# 問題13　階数三の任意の盤からサボテンを付けた橋の列へ

2026年12月28日。[階数三の共通表](RankThreeTables.md)を使って根を移す。橋の列の途中にサボテンを許すと閉路階数に上限がなくなる。数値の下界を打ち切る位置を一つ変えるだけで、共通表を作り直さずに済む。

## 1　主張

頂点を共有しない有限単純無向連結グラフ $A_0,\ldots,A_s$ にそれぞれ一点 $x_i$ を選ぶ。$A_0$ は閉路階数三以下、$A_i$（$i\ge1$）はサボテンとする。サボテンは各辺が高々一つの単純閉路に属するグラフで、一点も許す。辺 $x_{i-1}x_i$ を一本ずつ加えたグラフを $G$、指定根を $x_s$ とする。$s=0$ でもよい。

**定理（計算機援用）。** [満杯から独立配置にする規則](Slope.md)で、通常の跳躍と根操作 D、U、L を一手ずつ、根を埋める C を無料とした最小手数を $m$ とする。点数 $n$、独立数 $\alpha$ により
$$
                 5d(G,x_s)=5(m+\alpha-n)\le n.
$$
さらに二点以上の場合、[共通表](RankThreeTables.md)と同じ形式で後述の 12,172 表の少なくとも一つを保証する。

例えば階数四の盤で、根が 2-コアの外にあるとする。根からコアまでの道の辺を外し、最初に入るコアの点を $p$ とする。$p$ から一本の橋を渡った側が階数三なら、その側を $A_0$、橋を渡る前の $p$ 側の残りを $A_1$ とすればよい。$A_1$ は階数一なのでサボテンである。先に外した道を $p$ から根に向かって順に加えれば、各段の付属部分は木である。

## 2　正の下界を残す位置

二点以上の $A_0$ には[階数三の定理](RankThreeTables.md)の $\mathcal L$ を、他の部分には[サボテンの定理](CactusAll.md)の $\mathcal F$ を使う。根同士を結び左の根を残す演算を $M$ とする。$A_0$ が一点なら $G$ もサボテンなので、$G$ 自身に $\mathcal F$ が使える。

表のビットは $t=\alpha-\alpha(G-x_s)$、各項は語別の終点の駒数 $g$ に対する $f=n+5(g-\alpha)$ の下界である。根空の制限と二項の和も使う。$M(P,Q)$ の独立数は両側の和から $t_Pt_Q$ を引き、ビットは $t_P(1-t_Q)$ となる。手順の結合規則は[木の証明](TreeCost.md)と[サボテンの証明](CactusEars.md)のものをそのまま用いる。

これまでの計算では下界が大きいときに 8、二項の和では 16 に切り下げていた。まずこれまで通りに入力表を受け取り、**新しい結合の結果だけ**を 9、和では 18 で切り下げる。打ち切りは保証を弱めるだけであり、同じビットで全欄がより強い表を用いると結果も少なくとも同じ強さになる。負の下界を捨てる位置は従来通りである。

ある一語で $f-5(C+L-U)\ge0$、または二語の和で同じことを示せば、手数が $n-g+C+L-U$ であることから結論を得る。これを合格とする。入力の一例として、検査器の出力順で添字を零から数え、
$$
 Z=M(\mathcal F[0],\mathcal L[11110]),\qquad
 W=M(e,M(M(e,e),M(e,Z)))
$$
を取る。$e$ は一点である。$W$ で上式左辺の下界の最大を一語の欄、二語の和の欄でそれぞれ求めると、打ち切り 8 では $(-1,-1)$、9 では $(0,0)$ になる。これは入力表の結合だけを使った判定の限界であり、盤の反例を意味しない。

## 3　閉包と再現方法

[階数三以下の検査](RankThreeTables.md)の出力を使う。$\mathcal K$ に $\mathcal L$ の表を追加して、$P\in\mathcal F$ による $Z\mapsto M(P,Z)$ で閉じるまで広げる。$\mathcal K$ の外に得た 5,526 表を合わせ、弱い方を残した 12,172 表を $\mathcal C$ とする。

[検査器](check_cactus_bridge_chain.cpp)は生成後、$\mathcal C$ が $\mathcal K,\mathcal L$ を覆うこと、全ての表が合格すること、$\mathcal F\times\mathcal C$ の全 5,927,764 組の結合も $\mathcal C$ が覆うことを、追加を許さず再検査する。$\mathcal K$ は二点以上のサボテンの表を覆う。これで橋の本数に関する帰納が成り立つ。

このディレクトリで C++20 と Python 3.12 を使う。

~~~sh
set -e
d=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic check_rank_three_tables.cpp check_rank_three_contacts.cpp -o "$d/tables"
"$d/tables" "$d/rows"
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic check_cactus_bridge_chain.cpp -o "$d/bridges"
"$d/bridges" "$d/chain" <"$d/rows"
python3.12 -B check_cactus_bridge_chain_small.py <"$d/chain"
~~~

最後の二つの出力は次の通り。

~~~
cutoff 8 margins -1 -1
cutoff 9 margins 0 0
extra 5526 compressed 12172
verified 5927764
ranks [(3, 2704), (4, 952), (5, 1), (6, 1)] depths [(1, 1788), (2, 1389), (3, 421), (4, 56), (5, 4)]
total 3658 fields 146320
~~~

[別計算](check_cactus_bridge_chain_small.py)では六点以下で階数三の盤から出発する。四点以下で高々一閉路の部分を総点数九以下の範囲で順に付け、各部分の接続点を全通り試す。同型なものも含む。これに四点完全グラフから三角形を二つ、三つとつなぐ例を加えた。盤面の直接探索で 17 語の終点を調べ、ビットと 40 欄を同時に保証する表があることを照合した。

[原典 §5 (i), (ii)](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8) の一穴と辺削除からの派生問題である。[既往の文献記録](PriorSolitaire.md)、[REGS](https://dwest.web.illinois.edu/regs/foolsol.html) と、fool’s solitaire、cactus、bridge、cyclomatic number などの組合せを調べた。今回の定理の新規性は未確認。AI による研究と検算で、人による独立査読と Lean 形式化は未了である。橋の列で結べない位置への根の移動や、両方の端にサボテンでない盤を置く場合はこの定理の範囲外である。
