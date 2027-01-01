# 第35巡　指定根での手数と短い部分語の種類数

2027年1月1日。[第34巡](../research-round-34/README.md)からの続き。[評価と未解決点](Review.md)・[追試案内](Verify.md)。AI による研究ノートで、人による査読は未了。

## 問題13　どの根を指定しても手数を抑えられるか

[原問](https://dwest.web.illinois.edu/regs/foolsol.html)では満杯から一穴を選ぶ。[今回の派生問題](../lean/edge-loss/Slope.md)は二点以上の有限単純無向連結グラフと指定根の組を全て扱う。相異なる三点の道で $110\to001$ と跳ぶ O のほか、根で補給 C、単独除去 D、隣駒との同時除去 U、隣の穴への移動 L を途中でも許す。満杯から独立配置までの C 以外の最少手数を $m$ とする。

点数を $n$、独立数を $\alpha$、被覆数を $\tau=n-\alpha$、通常と分数の最大マッチング数を $\nu,\nu^*$ とする。
$$
 d=m-\tau,\quad 1/\gamma=\sup d/n,\quad t=\tau-\nu,\quad r=2(\nu^*-\nu).
$$

一般には **[$4\le\gamma\le5$](cover/All.md)**。中間予想 $2d\le\tau$ は全ての根について成り立つ。奇閉路を二通りに切ったときの得点を同じ二本の腕で比較し、黒黒の組と奇閉路を同時にいくつでも扱えるようにした。[近傍による二局の評価](../research-round-34/paired/Delta.md)と合わせると、空集合を含む独立集合 $A$ について $\delta_2=\max_A(|A|-2|N(A)|)$ として $4d+1+\delta_2\le n$。$5d\le n$ は $\tau\le2n/5$ なら従うが、一般には未決である。 [七点以上では $4d+3\le n$](root/Three.md)。十一点と十五点に等号があり、この加法定数は最良である。

### 点数を制限しない結果

|仮定|どの根で何が言えるか|証明の要点|
|---|---|---|
|全ての盤|$2d\le z\le\tau$、$2d=\tau$ なら根は葉。各 $\tau$ で最大の $d$ は $\lfloor\tau/2\rfloor$|[二つの切り方](cover/All.md)と[根の型ごとの評価](root/Four.md)|
|$t\ge1$|$2d<\tau$。特に $t=1$ なら $2d\le\nu$|[奇閉路から取り出す一点](cover/Forced.md)。$2d=\tau$ なら最大独立集合は一つ|
|$\tau\le14$|$2d\le\tau$。$\tau=13$ で $d=6$ は鋭い|[露出点を終点から選ぶ](cover/Thirteen.md)|
|$\tau\le20$ または $n\le44$|$2d\le\tau$。違反なら $r\ge1,\ t-r\ge2$|[余る黒点の数を残して](cover/Half.md)[被覆数の必要条件](cover/Width.md)を使う|
|$\nu\le10$|$2d\le\nu$|[余る白点も固定せずに組を選ぶ](counter/LowMatching.md)|
|$t=r$|$2d\le\tau$。一般には $2d\le\tau+t-r$|[黒黒の組を固定する](cover/WhitePairs.md)ことで[一閉路の全根](cover/OneCycleAll.md)、[任意本数の奇閉路](cover/EqualGap.md)、[黒黒の組が残る場合](cover/OddCycleGap.md)を順に扱った|
|$t-r\le1$|$2d\le\tau$。特に $t=1$ は全て解決|[一つの組に白への辺を残す](cover/OnePair.md)方法と[奇閉路への交互道を同時に扱う](cover/OnePairCycles.md)方法|
|$r=0$ または $t\le2$|$2d\le\tau$。完全マッチングを持つ全盤を含む|[二組の位置で偶閉路の向きを選び](cover/TwoPairs.md)、[印を三種類にして組数の上限を外す](cover/Saturation.md)|
|全域木で白は独立、各黒の白隣点は二つ以上。追加辺は下記の二種|$5d\le n-1$、黒根では $5d\le n-2$。木で白隣点が三つ以上の黒は終点で全て空|[黒い終駒の役割に合わせた二通りの補修](counter/HighBranches.md)|

最後の行で、**任意の黒黒辺**と、木で白隣点が三つ以上ある黒点への任意の白黒辺を同時に加えられる。[星](matching/Star.md)・[黒三点の間](matching/Triples.md)と範囲を広げ、[白黒間が森なら黒黒辺に制限が要らない](counter/Branches.md)と分かった。最後に白隣点の多い黒点を空にできたので、そこから白黒間に閉路を作ってもよい。

さらに木で白隣点が二つだけの黒点 $v$ を一つ選び、そこから白点へ自由に辺を加えても、[木で根から $v$ まで二十八辺以内](counter/OneMore.md)なら $5d\le n$ である。$v$ も終点で空にする。根から $v$ の白い隣点まで木で二十七辺以内でもよい。

[九点の枝を束ねた族](matching/NineSpokes.md)では木の手順で得られる最小費用に任意のグラフの独立数が現れる。追加辺を使えば全根で五倍評価が成立する。[複数点への取り付け](matching/PairedSpokes.md)では準備と追加辺の使用で異なる二本を組にできる。

[黒黒の組の一端を減点から外せる十分条件](cover/Protected.md)もある。一方、[到達できる途中配置で一組につき二駒の減点が必要な例](matching/RepairCost.md)は、任意の本数の組で同時に起こる。

### 二局の和

初めに D または U を使い以降は O のみとしたときの最大残数を $F,M$ とする。$z=2\alpha-1-F-M$ と置くと $2d\le z$。予想 (P) は $F+M\ge\alpha+n-2\nu^*-1$ で、$z\le\tau-2t+r$ と同値である。$t=0$ なら成立するが、一般には未決である。

* 独立集合 $T$ の近傍 $S$ を $T$ にマッチし、残部を $R$ とする。$S$ の二点から $R$ 内で距離二の二点に接続できるとき、[元の占有を戻す三手](root/Insertions.md)を途中に挿入できる。[異なる成分を結ぶ中心](root/BridgeLeaves.md)とも[同じ二局で使える](root/Compose.md)。例えば $|T|-|S|=n-2\nu^*$、$R$ が連結で全ての中心をこのような対に分けられるなら、全根で (P) が成り立つ。 [隣接する接点の処理](root/Adjacent.md)によれば、残部の最小次数が二以上で、全ての接点が相異なり連結な部分を作る場合もよい。
* [七点](root/SevenBoth.md)、[九点](root/NineBoth.md)、[十一点](root/ElevenBoth.md)を調べ、[長い耳を加える方法](root/LongEars.md)と[残った五点の処理](root/FiveBoth.md)により、非完全な自由成分は大きさや出口の数を問わず二局で二駒の加点を得た。[自由三角形と対応三角形](root/TwoTriangles.md)にも条件付きの加点がある。
* [対応三角形の重み](root/Triangle.md)を小さくできる別の評価と組み合わせると、[完全成分の数が消える](root/CliqueBound.md)。これは途中の下界 [$58/15$](cover/Half.md) に用いた。
* [通常と分数の両方で使える辺](cover/Entry.md)、[葉根から各接点への制限](root/Leaf.md)、[一成分への移行](cover/Component.md)に続き、[補給を使う二局の得点和](root/Additive.md)で複数成分の改善を足せた。$t=1$ の (P) に反例があれば、その中で最少点数のものの根は葉ではなく、臨界独立集合の共通部分の外にある。
* この共通部分を $T$、$S=N(T)$ とする。[奇閉路に入ることが避けられない点を使う](cover/Forced.md)と、$t=r=1$ で根が $S\cup T$ にある場合にも (P) が成立する。

### 二十七点までの五倍評価

$5d>24$ なら $d=5$ が必要である。優先した $(\tau,\nu)=(10,9),(11,9)$ はマッチング数十以下の定理で除外した。残る六組を $t,r$ で分けた。[被覆数とマッチング数が等しい三組](counter/Equal.md)、[差を全て奇閉路が負う三組](counter/Cycles.md)を合わせ、$t=r$ なら全根で $d\le4$ を得た。[残る $t>r$ の四通り](counter/Surplus.md)では終点で黒い組をほどき、白点をマッチし直した。これで二十四点の全域を覆う。数えた生成式は盤の同型類と一対一ではない。

二十五点での違反には $\alpha\ge14,\ \tau\ge12$ が必要なので矛盾する。[区間を逆順で分割した再検査](counter/Intervals.md)を経て、[二十六点の三通り](counter/TwentySix.md)と[二十七点の九通り](counter/TwentySeven.md)を調べた。[前巡の二十三点まで](../research-round-34/counter/TwentyThree.md)と合わせて、**二十七点以下の全ての連結盤・指定根で五倍評価が成り立つ。**

## 通常の直線文法　長さ二の上限を一つ変えると何が変わるか

長さ $N$ の語で、長さ $h$ の異なる連続部分語数を $p(h)$ とする。空語、一文字、既出二語の順序付き連結を一規則とし、最少規則数を $g$ とする。

$N=2^k$、実際に使う文字数 $s=k^2$、全長で $p(h)\le sh$ とする。$p(2)\le s$ なら $g$ の最悪値は $\Theta(k^2)$、$p(2)\le s+1$ なら $\Theta(k^4/\log k)$。後者に $p(3)\le s+1$ を加えると前者の次数に戻る。[短い長さに任意の上限を置いた分類](grammar/Exact.md)の一例である。

1. [語ごとの上界と決定的構成](grammar/Profile.md)で、一定の $C$ を全長に使う $p(h)\le Ch$ の最悪値も導く。文字数を別に制限しない場合の下界は Kociumaka・Navarro・Prezza による。
2. [上限の係数が対数の冪などで減る場合](grammar/Decay.md)では、係数の減り方による最悪値の変化を求めた。二乗の逆数で減る場合には複数の長さからの寄与の和が必要になる。
3. [短い長さの制約と文字数](grammar/Exact.md)では、ちょうど $s$ 文字を使うときの存在条件と最悪値を与えた。[既報との比較](grammar/Review.md)には第34巡の通常文法と子長差を制限した文法の二稿の再検討も含む。
4. [連結での子長差の許容幅](grammar/Tolerance.md)により、規則数が通常文法から増える項を特定した。[許容幅の比が零に近付く場合](grammar/RatioBand.md)でも通常文法と同じ最悪次数を保てる範囲がある。
