# 問題13　白が二点多い葉根の盤では初手だけで被覆数の等号を外せる

2027年1月2日。[初期穴を選べる原問](https://dwest.web.illinois.edu/regs/foolsol.html)の[指定根の派生問題](../../lean/edge-loss/Slope.md)を扱う。[第35巡の七点以上の定理](../../research-round-35/root/Three.md)では途中の根操作を許している。枝を一つの盤として使うとき、途中の操作を外から実行できるとは限らない。そこで初手の後を通常跳躍だけに限定する。

## 定理

有限単純無向連結グラフの点を白と黒に分ける。白は独立で、各黒点が白い隣点を二つ以上もつ全域木があるとする。黒点数を $a$、白点数を $a+2$ とする。木の白黒辺だけで、空でない黒点集合 $X$ は $|X|+1$ 点以上の白に接する。実際、$X$ とその白い隣点でできる森に辺が $2|X|$ 本以上ある。従って独立数 $\alpha=a+2$、最小頂点被覆数 $\tau=a$ で、白は唯一の最大独立集合である。

元のグラフの白い葉を根 $x$ とする。満杯から根を空にする D または根とその隣点を空にする U の後、相異なる三点の道での通常跳躍 O（$110\to001$、両端の隣接可）だけで独立に残せる最大駒数を順に $F,M$ とする。

**定理（計算機援用）。** $a\ge8$ が偶数なら
$$
 \boxed{\quad \min(\alpha-F,\ \alpha-1-M)\le a/2-1 .\quad}
$$
すなわち D の局で $a/2+3$ 駒以上か U の局で $a/2+2$ 駒以上を得る。手数では二局の良い方で $3a/2-1$ 以下である。黒黒辺を許す。

## 証明

結論に反すると仮定する。このとき
$$
             F\le\alpha-a/2,\qquad M\le\alpha-1-a/2.                 \tag{1}
$$
[前巡の得点と合同条件](../../research-round-35/root/Three.md#4どの大きさでも使える有限表)を使う。木を $x$ から読み、各黒とその白い子一つを組にする。各組に空きがあるところで白の駒を $P$ 個数えれば、全辺を戻しても衝突の相手から黒を越して組の白に跳び続けて、その数以上を独立に残せる。どの衝突にも黒があり、組の空きは保たれ、総駒数は減る。

一局の得点は $2a+4(P-\alpha)$。従って根で D、U、その二局の和の欄の下界が順に $0,-4,-4$ のどれかを超えれば (1) が破れる。**この三欄だけ**で[検査器](../../research-round-35/root/check_three.cpp)の最終判定を行う。部分木の他の語は辺をまたぐ通常跳躍を組み立てるために残す。全規則の閉性と黒点数八以上での偶奇による区分は従来と共通である。

1. 木の辺数は $2a+1$。黒黒辺が一本か、白に三点接する黒が一つある。根の先の三型 $D_0,D_1,D_2$ のうち、この判定で残るのは $D_2$ だけである。従ってどの許された木も $x-y-p-z$ の先で黒点 $z$ から非自明な二枝に分かれる。各枝の入口は白である。枝間に辺があれば、その辺を加え、閉路上で $z$ から一方の枝へ出る辺を消せる。黒の白い隣点は全て二つ以上のまま、$z$ は二つになる。これは $D_2$ に反する。ゆえに黒黒辺も含めて枝間に辺はない。
2. 枝の黒点数を $a_i$ とすると $\alpha_i=a_i+1$、$a_1+a_2=a-2$ である。入口 $u_i$ を根にした量を $F_i,M_i$ とする。全体の U 後、$i\ne j$ とし、$M_i$ の相手 $b$ を使って
   $$
            (z,p,y),\quad(b,u_i,z),\quad(u_j,z,p),\quad(p,y,x)
   $$
   と跳べば $x$ は埋まり $y,p,z$ は空で、$M\ge1+M_i+F_j$。$x$ は元の盤でも葉なので、枝内で得た全駒を数えられる。(1) から $M_i+F_j\le(\alpha_1+\alpha_2)/2$。一方、白い入口は必須点だから[一穴](../../research-round-29/half/LowSupport.md)と[二穴](../../research-round-32/verification/Two.md)の下界で $F_i\ge\lceil\alpha_i/2\rceil,\ M_i\ge\lfloor\alpha_i/2\rfloor$。両向きを加え、四つ全てが等号となる。
3. 枝にも組を使った補修ができる。従って各枝の三欄には[前巡の式 (8)](../../research-round-35/root/Three.md#5同時等号が可能な枝の大きさ)の上界が必要である。全体の三欄と合わせると $(a_1,a_2)$ は順序を除き $(2,4),(3,3),(2,6),(4,4),(4,6),(6,6)$ に限る。四または六の枝では入口に木の子が二つ以上あると三欄の上界を満たせない。木にない入口の辺を加えれば閉路上で相手の黒のもう一辺を消せるので、入口は誘導部分グラフでも葉である。独立数五または七での同時等号は[葉根の分類](../../research-round-29/half/TwinEnd.md)に反する。三の枝では独立数四で $F_i=M_i=2$ が必要となり、[七点の全件検査](../../research-round-35/root/ExtraLeaves.md#4再現方法と範囲)に反する。$\square$

## 追試

リポジトリ直下で Apple Clang 21、C++20、Python 3.12 を使用。外部入力なし、アサーション有効。`OPENINGS_ONLY` の有無で変わるのは `strict_cost` の根での判定だけである。

~~~sh
set -e
d=$(mktemp -d)
src=research-round-35/root/check_three.cpp
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic -Wno-unused-function -DSIX_MORE "$src" -o "$d/old"
"$d/old" > "$d/old.log"
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic -Wno-unused-function -DSIX_MORE -DOPENINGS_ONLY "$src" -o "$d/du1"
"$d/du1" > "$d/du1.log"
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic -Wno-unused-function -DSIX_MORE -DOPENINGS_ONLY -DREVERSE_RULES -DFULL_THREE -fsanitize=undefined -fsanitize-trap=undefined "$src" -o "$d/du2"
"$d/du2" > "$d/du2.log"
cmp "$d/old.log" "$d/du1.log"
cmp "$d/du1.log" "$d/du2.log"
cat "$d/du1.log"
python3.12 -B research-round-35/root/check_extra_leaves.py
~~~

通常版、初手限定版、初手限定で規則を逆順にして閉性以降で全同期を使う未定義動作検査版の出力が一致した。生成規則の直積 36,102 件、三型の最終候補数は順に 0、0、3。二枝の 4,761 組中 92 組、黒の和が六の 47 組中 4 組が全体の条件を通り、枝の上界を加えるとそれぞれ 6 組、3 組。非葉の四と六で 8、26 結合を除いた。七点検査は `arms 1504 1 53 0`。別ビルドは同じ同期実装を使う。AI による研究で、Lean による形式化、人の査読、初出確認は未了である。
