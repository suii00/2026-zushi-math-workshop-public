# 次の研究で何を確かめるか

2026年12月30日。[全体評価](RESEARCH_REVIEW.md)に基づく優先順。最優先は問題13の $\gamma=5$。[第28巡から引き継いだ](research-round-28/Review.md#5第29巡への引き継ぎ)距離二の葉の二必須点は[第29巡](research-round-29/README.md)で解決した。

## 1　問題13　指数の極限を決める一成分と半分予想

**半分予想の現状（2026年12月28日）**　[公開 Lean 証明を再ビルド](lean/solitaire-half-audit/README.md)し、二頂点以上での原問の肯定を確認した。下記の第2項は別証明の候補として読む。独立した問いは、[葉のある盤での真の不等式](research-round-29/half/LowSupport.md)と[次数二の制約](research-round-29/half/FreeDegree.md)から、自由穴の等号 $2F=\alpha$ を四角形に限れるかである。

第22巡で[二駒の指数 6](lean/edge-loss/Save6.md)、[三駒の指数 11](lean/edge-loss/Seventeen.md)、[固定した幅の振動式](lean/edge-loss/AllExponent.md)が得られた。次の問いを優先する。

1. **指数の係数を決める。** [同時極限](lean/edge-loss/Joint.md)の係数は [$133/37\le\gamma\le5$](research-round-32/matching/Twelve.md)。$\gamma=5$ は、全ての根付き連結グラフで[最少手数の超過](lean/edge-loss/Slope.md) $d=m+\alpha-n$ が $5d\le n$ を満たすことと同値である。
   - **最初の問い。** 満杯から独立配置まで、通常の跳躍を一手、根と隣点の同時除去を二手とし、根の補給・単独除去・隣への移動は無料とする。この費用を全ての盤・根で $n-\alpha+n/5$ 以下にできるか。[価格を $(1,0)$ に固定した同値](research-round-29/spectrum/Budget.md)で十分である。個々の盤で元の最適値との一致は不要。別の同値として、[元の費用で各盤に一つ良い根があること](research-round-29/spectrum/Separate.md)を示してもよい。
   - **第32巡の最優先。** [二流入の条件を穴に適用した整数計画](research-round-31/exchange/Flow.md)で、[U を省き](research-round-30/NoU.md)、終点の穴が頂点被覆となる O,C,D,L の整数回数を、全ての盤・根で $O\le\tau+n/5+o(n)$ に選べるか。誤差は一様とする。収支と各消費点への二単位の流れを同時に満たせば、順序は[一般定理](research-round-31/exchange/Entries.md)で付く。[各点数での極限](research-round-29/spectrum/Budget.md)からこの漸近形で十分である。
   - [有料手の回数だけを指定した後の必要十分条件](research-round-32/counts/Project.md)が分かった。根の隣点に辺がなければ各領域で代表を個別に選べばよい。辺がある場合も、[個別に選べる最少費用 $q_2$ との差は $\lfloor q_2/12\rfloor$ 以下](research-round-32/counter/Collision.md)。三、四点の領域では外への出力を保って隣の代表に渡せる場合がある。より大きな領域でも費用を増やさず互いに渡せるか。正の流入だけなら[木で線形にずれる](research-round-32/counter/Weak.md)。
   - 手順の独立の問いとして、[一個消費で合法列を直線文法にする定理](research-round-32/counts/SLP.md)と[倍と半分だけでの PSPACE 完全性](research-round-32/counts/Dyadic.md)の境界を調べる。保存重みの種類数と比により、どこまで多項式個の規則で実行例を記述できるか。
   - [二点以上の連結盤の一般評価](research-round-32/matching/Twelve.md)で $133d+48\le37n$ を得た。普通の十二組ごとの補正をなくせるか。特殊な場合に使えるのは [最大マッチング数 $\nu$ が $\tau$ に一致する盤での $2d\le\tau$](research-round-32/matching/CoverPair.md)。$\nu<\tau$ で二穴目の選択を生かし、$2d\le\tau+(\tau-\nu)$ を補正なしで示せるか。終点を固定できない環状の例では、[最大独立集合を保つ全ての辺の追加](research-round-32/counts/FullRing.md)にも $5d\le n-6$ が成立する。
   - [複数の中継点](research-round-31/cycles/Branches.md)では長さ34以下なら接続位置自由。長い閉路の[唯一の最大独立集合に終点を固定すると破れる](research-round-31/cycles/Ring.md)。[等号サボテン](research-round-31/extreme/Critical.md)と[全二部グラフを含む四倍評価](research-round-31/matching/Quarter.md)の間を調べる。枝では[五価格と三手の限界](research-round-31/arms/FivePrices.md)・[最大差](research-round-31/arms/Gap.md)が決まった。[順序だけで一手損する例の有無](research-round-31/arms/Quota.md)は各一枝の D 禁止に帰着した。
   - [全根での $2d+1\le\alpha$](research-round-29/paired/Paired.md)、[二点以上での $d+1\le2\nu-\tau$ と $4215d+1602\le1204n$](research-round-31/matching/Deficiency.md)と[二つの等号例の分類](research-round-29/half/TwinEnd.md)により、反例には $5\alpha>2n+10$、独立数が奇数なら $5\alpha>2n+15$ が必要。[輸送の消去](research-round-29/dual/Transport.md)や[移動の禁止](research-round-29/dual/NoMove.md)で生じた違反は元の問題の反例に数えない。
   - [一穴の最悪の不足率を使う同値条件](lean/edge-loss/PriceTransfer.md)から、二つの収支をともに非正にする混合を探す。最適な台は高々三種類だが、どの手順を使うかは盤ごとに選ぶ。反例探索では根の費用が既知の上界内でも双対価格を替え、一本の腕から無限族を作れるか調べる。[二系列による価格の制約](lean/edge-loss/OpeningMix.md)で候補を減らし、残るものでは C と L の使用数を追う。[従来の成分ごとの分解](lean/edge-loss/CutResidual.md)に一穴と二穴の対の評価を組み込めるか。
   - [奇数長の腕を混ぜた木](lean/edge-loss/OddSpider.md)では腕長に対して指数的な周期が現れる。[腕が全て六以上の偶数](lean/edge-loss/EvenSpider.md)なら三本で一組にできる。[固定した反復盤の一般定理](lean/edge-loss/ReplicaPeriod.md)で等差列上の最終周期性は分かった。[偶奇の混合](lean/edge-loss/MixedSpider.md)で長さ六以上なら厳密値を得た。[分岐点二つの木](lean/edge-loss/TwoStars.md)は一次係数が整数で最小周期を任意にできる。[分岐点一つのときの丸め](lean/edge-loss/ArmRounding.md)は六以上の混合で二駒差と周期を決める。[任意個の分岐点を中央につないだ場合](lean/edge-loss/ManyStars.md)は同じ奇数長で本数が多ければ決まる。短い腕や、場所ごとに長さが違う場合に何が変わるか。
   - [星形の腕を複数の場所で組にする最大流](lean/edge-loss/StarMatching.md)の誤差を抑え、長い道や四角形を含む腕も扱えるか。損失率 $1/9$ の必要条件を腕の形を指定せずに導けるか。
   - [固定の外側に腕を繰り返すときの価格](lean/edge-loss/ExteriorPrice.md)を使い、多角形の原点に近い頂点で生じる障害と、有限本の腕での手順の順序による障害を分ける。
   - [根の各隣点が切断点である最小反例](lean/edge-loss/MoveToLeaf.md)に絞り、[根の先の複数の腕](lean/edge-loss/RootBundles.md)には一度だけの切り上げで足りる範囲が分かった。[各隣点の奥で階数五以上が必要](lean/edge-loss/PrivateArm.md)と分かった。葉の根を優先し、[一本道を二点短縮できる長さの制約](lean/edge-loss/StemLimit.md)は[二本の櫛の木](lean/edge-loss/CombDelay.md)で鋭い。[櫛が四本](lean/edge-loss/CombStem.md)なら対数の長さで安定する。中心二つを道で結んで両側の価格を調べ、根から離れた切断点でも余りを合算できるか考える。
   - **閉路階数の制約を外す。** [階数三以下の表](lean/edge-loss/RankThreeTables.md)と[階数四の全根](lean/edge-loss/RankFourAll.md)で葉も付け根も任意に取れる。[階数五で根がコア上の場合](lean/edge-loss/RankFiveCore.md)に加え、[コアの点に直接付く葉](lean/edge-loss/BranchParent.md)も解決。[非葉接点の補修](research-round-29/rank/Nonleaf.md)と[二葉の親の比較](research-round-29/rank/Leaves.md)で距離二の葉も全て解決した。[連続する二距離の葉根から短い方の全根へ移る定理](research-round-29/rank/BridgeSide.md)と[距離35以上での保証](research-round-29/rank/Distance.md)により、調べるべき葉根は距離3〜34で足りる。[根に木を付けるときの七つの極小元](research-round-29/rank/MinimalTrees.md)は距離二の非葉根にも使える。距離3の葉根で、入口側へ返す根操作と終点の空きをどう両立させるか。[根を除いた残りの階数二以下](lean/edge-loss/BranchApex.md)も解決した。[サボテンと θ 型を指定点で橋により結ぶ操作](lean/edge-loss/ThetaProducts.md)は何回でも使える。[プトレマイオスグラフ](lean/edge-loss/Ptolemaic.md)も出発点にできる[クリーク間の全結合](lean/edge-loss/CliqueProducts.md)を解決した。境界の一部に限る場合や、複数の点に別々の橋を付ける場合を調べる。[未使用辺と一度使った辺の一斉延長](lean/edge-loss/StretchCost.md)では、未使用辺を組にすると必要な余裕を減らせる。
   - **閉路階数を制限しない方法。** [一点を除くとサボテンの森になる場合](lean/edge-loss/CactusApex.md)は、[その点を避ける最大独立集合がある](lean/edge-loss/CactusOptional.md)、[除くと非連結](lean/edge-loss/CactusDetached.md)、[除くと森](lean/edge-loss/CactusWood.md)のいずれかで全ての根を扱える。残る短い閉路の接点と、[七内点の弧](lean/edge-loss/CactusWideMarks.md)で分岐点の位置が $\{4\}$ または $\{3,5\}$ の場合を調べる。一般の下限を改善するため、通常の対が少ない場合にも手数を節約できるかを調べる。
   - **鋭さの確認。** [木での極限](lean/edge-loss/TreeOptimal.md)は $31/6$。[サボテンでの上界](lean/edge-loss/CactusRank.md) $31d\le6n+2\beta-1$ が、閉路が辺を共有する場合にも使えるかを調べる。[二本の枝での指数上界 $5k-1$](lean/edge-loss/EvenFans.md)をさらに改善できるか、[サボテンで得た定数誤差](lean/edge-loss/CactusPrice.md)が一般の頭部でも得られるかも問題になる。
2. **差三で半分を保証する別証明を調べる。** 二頂点以上の連結盤で最小頂点被覆数と最大マッチング数の差が[零](lean/edge-loss/KonigHalf.md)、[一](lean/edge-loss/OneGap.md)、[二](lean/edge-loss/AllTwoGaps.md)なら解決した。差三では[被覆の分解](lean/edge-loss/CoverMatch.md)で得た三対について、[追加三点以内でつながる場合](lean/edge-loss/ThreeConnectors.md)、[ある一対から他の両対までの距離が三以下の場合](lean/edge-loss/CrossingArms.md)を解決した。
   - [三本の腕までの定理](lean/edge-loss/StarJoin.md)から、最小の追加点集合の内部にマッチング辺を一本以上取れる場合に絞れる。[残りの連結性を仮定しない狭義 Hall の定理](lean/edge-loss/OwnerArcs.md)で等号部分の成分への接続も処理できるか。[内部辺を最多に保った未被覆点の選択](lean/edge-loss/RestrictedMatching.md)を使い、奇数点の腕で切断位置に合わせて未被覆点を移せるか調べる。
   - [一点から各対までの距離が二以下の場合](lean/edge-loss/RadiusTwo.md)を解決した。[三点と一点の腕で三点側に内部辺が一本ある場合](lean/edge-loss/ThreePlusOne.md)も解決した。[追加四点で二対が隣り合う場合](lean/edge-loss/FourEnding.md)を経て、[三対を追加四点以内でつなげる全場合](lean/edge-loss/FourConnectors.md)を解決した。[二対が隣接し最適化後も未被覆点が残る場合](lean/edge-loss/OddArmSweep.md)は任意長で解決。[内部完全被覆かつ交互の場合](lean/edge-loss/EvenArmSweep.md)も解決。[残る一か所の BB](lean/edge-loss/SwitchArmSweep.md)も解決し、内部の辺で完全被覆できる場合を終えた。[外との組の混在](lean/edge-loss/PivotArmSweep.md)も解け、次は全ての最短接続で二対の間に辺がない場合。[中央に対がある二本の腕](lean/edge-loss/PairAxis.md)を[両腕の末尾の二組](lean/edge-loss/AxisEnds.md)の指定まで弱めた。[二本の腕の末尾の制限](lean/edge-loss/ExposedExternal.md)は、最適化後にも未被覆点が残れば外れた。次は内部点が一点の腕で指定先が他の指定と重なる場合と、全点が覆われ両腕の中央寄り二点とも必須になる場合を扱う。全て被覆される五点以上の腕で、中心から一度外した枝をどこまで復元すれば切り口を移せるか調べる。
   - [対を除くと連結で狭義 Hall の場合](lean/edge-loss/ConnectedStrict.md)は本数制限なしに解決した。[等号部分の各成分が四点以下の場合](lean/edge-loss/RigidFour.md)も解決した。[全域道を持つ二部成分一つ](lean/edge-loss/RigidPath.md)から[任意個の場合](lean/edge-loss/RigidPort.md)へ進めた。[対の除去後に全域道がある場合](lean/edge-loss/TraceableKE.md)は二部性も不要。分岐や非二部の成分も混ぜられるか。[等号部分が二部なら独立な端点から交互道を同時に点素にできる](lean/edge-loss/RigidRoutes.md)。行き先の置換を二つの手順で処理できるか。非連結なら対の端から他成分への接続を調べる。
   - [共通の根から交互路でつながる場合](lean/edge-loss/AlternatingTree.md)の指定を緩める。[各対の片端が単体的な場合](lean/edge-loss/SimplicialPairs.md)を含む[三角形を使う方法](lean/edge-loss/TriangleCover.md)では、片端との隣接だけで足りる条件を探す。[同じ点に付く二対以上](lean/edge-loss/PairInsertion.md)を外すとき、切断される残りの成分を独立に処理できるか。
   - [各対が同じ閉近傍と交わる場合](lean/edge-loss/InsideCentre.md)は対の本数・対どうしの辺を問わず解決した。中心からの距離を二に延ばす場合、[別々の成分の腕](lean/edge-loss/SeparatedSpokes.md)を距離四以上に延ばす場合を調べる。[外側のマッチングを道と奇閉路に分ける定理](lean/edge-loss/PathForest.md)により、差を固定せずに途中得点を合成できるか。等号となる候補の族で独立集合を取り替える方法も試す。
3. **辺削除で増える場合を広げる。** 単閉路グラフでは二駒増えるのは[長さ3と5以上](lean/solitaire-gain/OddCycleGain.md)に限る。[取り出し順の定理](lean/solitaire-gain/RemovalSwap.md)で四角形の場合が解けた。[階数を問わず最小は15点で全十三種類](lean/solitaire-gain/SquareMinimum.md)となり、15点以上の全点数で[向かいの辺を共有する例](lean/solitaire-gain/SharedSquare.md)がある。[階数を二次まで指定する構成](lean/solitaire-gain/DenseSquare.md)は[七穴](lean/solitaire-gain/SevenRank.md)と[八穴](lean/solitaire-gain/EightRank.md)で上端を達成する。[二点を除くクリークの禁止](lean/solitaire-gain/SquarePairs.md)から最終直線の傾きは $k-5$ か $k-4$。三点を除く場合を調べる。穴数 $k\ge9$ でも $n\ge2k+1$ が必要か、$4+(k-5)(n-k-6)$ が上端かを調べる。[開近傍での切り詰め](lean/solitaire-gain/TwinSeries.md)で固定した穴数ごとなら有限判定できる。[三点の共通隣点での縮小](lean/solitaire-gain/TripleShadow.md)から、同時に増やせる型を三点以下の集合族で制限する。[非同型数](lean/solitaire-gain/TwinGrowth.md)の次数については $2^{k-4}+8$ が九穴以上でも上界になるか、一駒にできない被覆の構造から調べる。向かいの辺が削除後の橋でも、[十五点から不合格の単閉路がある](lean/solitaire-gain/BridgeDelay.md)。最初に橋を渡った直後への合流を外し、手順の選び直しとその先での合流を調べる。
4. **損失辺の分布を精密化する。** [黄金比と分布の英語稿二本](research-round-25/solitaire/README.md)は[偶数長の訂正](lean/edge-loss/ForcedPair.md)を反映して組版した。整数の境目で損失辺が二本となる確率を精密化する。さらに[二形の外の相対個数](lean/edge-loss/ThirdRelative.md)で閾値が対数の二乗程度でも誤差を抑えられるかを調べる。とくに入口の一つ前に接する項の大きさと、二項分布の累積確率を近似する誤差を分けて検討する。

### 第22巡までの経緯と当時の問い

[一辺を消すときの頻度](research-round-21/solitaire/README.md)で、損失幅 $k$ は固定したままにする。非同型数の比について

$$
R_k(n)=\frac{1}{n}\log_2\frac{ED_k(n)}{i(n)}+\log_\varphi n
$$

は有界となった。$k=1$ では[全体での振動](lean/edge-loss/Oscillation.md)が決まった。**$k\ge2$ でも同じ幅で振動するか。** 道が一歩違うだけで、ほとんど $n$ 本の辺の選択が変わる。したがって一歩の違いはこの尺度でも見える。

[続編での進展](lean/edge-loss/Next.md)として、同型を除く分母の誤差はこの尺度で 0 に収束すると示した。道の偶奇と接続先の自由度を使った下界、深い点の個数を使った上界を得た。上界と下界に現れる丸めの周期は異なる。さらに損失の条件付き頻度は [$2\le k\le M_n$ の全域](lean/edge-loss/Omit.md)で $2^{-\Theta(kn)}$ となる。次に $k=2$ の指数の係数を調べる。

1. [十分長い道での指定辺の損失](lean/edge-loss/EdgeLoss/Tight.lean)は片側 $3p$ 本の枝なら $2p-1$。[完全グラフに接続した場合](lean/edge-loss/Exact.md)は[奇数個の内部頂点](lean/edge-loss/OddExact.md)も含め、任意の正の内部頂点数で削除後の厳密値が決まった。[密な遠端](lean/edge-loss/Dense.md)でも二条件は線形の余裕があっても足りない。[接続先の外部近傍を使う第三条件](lean/edge-loss/Third.md)を加えると、最小次数が線形なら切断条件の大きさに比例する余裕で足りる。
2. [道の終局を指定する](lean/edge-loss/Targets.md)ときも、補給側と入口だけが埋まった初期配置では、先端への到達半径の補正と接続密度の境目 $1/\varphi$ は変わらない。満杯の道の場合は、遠端を使い終えた後の占有隣点数が多ければ、指定した最大独立集合に戻せる。
3. [二つのハブを持つ一族](lean/edge-loss/Profile.md)では、全ての枝数・葉数と道の偶奇を合わせても、非同型数の剰余が約 0.348 の幅で振動する。一駒なら[五点の道への近道](lean/edge-loss/Fork.md)でこの剰余を一律に 9 上げられる。[葉を選べる全域木](lean/edge-loss/LeafTree.md)と[二種類の補給費用](lean/edge-loss/TreeWords.md)で全ての盤に同じ上界を得た。二駒以上では [$6k$ 点の木](lean/edge-loss/Six.md)でより強い下界がある。[深さの和を最小にする全域木](lean/edge-loss/Save6.md)で $k=2$ の条件付き割合の二進対数は $-6n+o(n)$ と決まった。[二駒の形の定理](lean/edge-loss/Rigidity2.md)で典型的な端部は[十二点の木](lean/edge-loss/Six.md)と[二つの四角形](lean/edge-loss/TwoSquares.md)に限られた。[二駒以上を失う辺が複数ある割合](lean/edge-loss/DoubleExponent.md)は $2^{-n+o(n)}$ である。三本以上での指数が 2 かを調べる。[二種類の相対式](lean/edge-loss/Relative2.md)と[近道が効く最後の一点](lean/edge-loss/Shortcuts2.md)から、[二種類が交替する整数](lean/edge-loss/Switch2.md)を特定した。この整数でどちらも無視できない比になる添字が無限にあるかを調べる。[三駒の上界](lean/edge-loss/Save11.md)は[十七点の頭部](lean/edge-loss/Seventeen.md)で達成され、一駒との指数差は 11 と決まった。[十九点以上で葉が二枚までの末端](lean/edge-loss/Fork12.md)では十二段まで進んだ。[根からの最長の道の外に十九点以下](lean/edge-loss/Height20.md)で、[道の各点に葉を付けるだけ](lean/edge-loss/Caterpillar12.md)では得られない末端で、ほかに等号を達成するものがあるか調べる。[交換が必要な枝の数](lean/edge-loss/ArmBarrier.md)が $8k/21+O(1)$ になる木がある。[固定した幅での個数比](lean/edge-loss/AllK.md)により、指数を求めるには独立数に $k$ 駒以上届かない盤を数えればよくなった。[腕を束ねる構成](lean/edge-loss/FansFull.md)の一駒当たり $16/3$ 点を[四角形を並べて](lean/edge-loss/SquareFan.md)五点まで下げた。接続が一点だけの枝でさらに下げられるか。逆に上界でこの係数まで近付くには、複数の枝で目標を替えつつ枝どうしで駒を受け渡す方法を調べる。

[全ての連結二部グラフ](lean/edge-loss/Thirds.md)で $4F\ge\alpha+1+3\Delta$ を得た。$\Delta$ は二部の大きさの差。[二つの部の得点](lean/edge-loss/Paired.md)の和を使うと $3F\ge\alpha+1$ となり、完全マッチングがあれば半分に届く。[重みを変える](lean/edge-loss/Weighted.md)と一方の部が最大独立集合なら半分に届く。[同じ最大独立集合を狙う二つの手順](lean/edge-loss/Mixed.md)で $9\alpha\le19F+3$ を得た。[目標を二つに分ける方法](lean/edge-loss/Half.md)で全ての連結二部グラフに対して半分下界を得た。完全マッチングの本数が独立数に等しく、補集合内の辺のために二つの部を使えないときにも半分を示せるか。

原問では[初期穴を指定した下界](lean/edge-loss/Complement.md)を得た。補集合の独立集合とそれに接するマッチングの和を使う。初期穴を選べるとき、各成分で一駒ずつ節約するにはどんな条件が要るか。

原問に向かう別の道もある。[一点を除くと森になる場合](review/apex.md)を起点に、二点を除くと森になる場合のうち、まず二点が隣り合い、残る木に両者の隣点がある場合を考える。同時に空ける必要がある穴がどこかを分類する。[頂点追加の反例](sprint-p13-newproof/sprint_report.md)により、終局の交わりが空という情報だけでは不十分である。

## 2　問題14　全ての頂点数で誤差を縮める

[第21巡の構成](research-round-21/labeling/gossip.md)は全域で $U(n)-f(n)\le3\sqrt n$。[第16巡の整数流](research-round-16/graphs/interior-gossip.md)は $n/2^{\lfloor\log_2 n\rfloor}$ が1と2から一定以上離れれば対数の二乗で済む。境界に近づく際に必要なグループサイズと丸め損失を、端からの距離で明示する。両構成を切り替えて全域の誤差が $o(\sqrt n)$ に入るかが第一目標。通話の順逆で得た[上界](review/labeling.md)も同じ変数で書く。60頂点の値は新しい方法を試す例として使う。

## 3　問題01　倍化が勝敗を変える仕組み

[一層の全周期の最大公約数と最小公倍数](research-round-31/nim/Rotation.md)は巻数で決まった。高さ42で可能な三倍を実際の初期条件が避ける理由を、次の高さへの遷移で表せるか。[任意次元の解の増え方](research-round-31/nim/Remainder.md)と区別する。

[解の有無と開始位置の復号](research-round-29/simplicial/Phase.md)では、固定差ごとに周期列との差が十分先の長さ $N$ の区間で $O(1+\log N)$ に収まるか、全ての $k$ について位置を法 $2^k$ で読み取れるかの二択を得た。後者が六山で実際に起こるか。解の高さの有界性とは分けて調べる。

[全ての山が正の二つの断面](research-round-21/simplicial/README.md)で、周期を支配するものを調べる。固定四山の和から対角線の有限性は分かるが、得られる状態数上界は粗い。[差1の将来の出力を決める追加の一ビット](research-round-26/simplicial/README.md)が分かった。[差5と6で過渡部分と周期部分に必要な高さを分けた](research-round-26/simplicial/Tail.md)。[差50まで](research-round-27/simplicial/Bands.md)では最小周期が2冪で、存在判定は最終的に64剰余で済む。[差75までの周期と十二段階の倍増](research-round-27/simplicial/Parity.md)を得た。[差131まで解の有無は最終周期的](research-round-28/simplicial/Census.md)。[差101と104の高さ](research-round-28/simplicial/NextPair.md)も確定した。[二つの高さにまたがる桁上がり](research-round-28/simplicial/Counter.md)と[三桁目の復元](research-round-28/simplicial/Decode.md)に続いて[差107、109、130の最小周期](research-round-28/simplicial/Transient.md)が判明した。差131では[高さ592の倍化と高さ594の長い過渡](research-round-28/simplicial/LongTransient.md)を区別できた。[差111](research-round-28/simplicial/Wide.md)と[差113](research-round-28/simplicial/Radius602.md)でも高さ制限を外せた。差115以降で、超過する位置が多い場合に層ごとの合流までの時間を抑えられるか。[共通周期の2冪部分の下界](research-round-28/simplicial/VertexPeriod.md)を[道三山の逆像](research-round-28/simplicial/InverseStrip.md)から個々の差に落とすとき、幅1024を外せるか、[高さ42で一ビットの違いから三倍の周期](research-round-28/simplicial/ThirdOrbit.md)が現れるのを原規則の初期化はなぜ避けられるか、[非拡大写像に対する最適観測回数](research-round-28/simplicial/Observation.md)を六山の許可条件でさらに短くできるかも調べる。[比較交換の回路](research-round-27/simplicial/Frontier.md)から任意の差で有界性と最終周期性が同値と分かった。[任意の差 $d\ge2$ で $h\equiv-1\bmod 2^d$ を覆えた](research-round-27/simplicial/Powers.md)。[2冪の高さで遠い過去に相手が必要になる](research-round-28/simplicial/PowerWindow.md)という条件を複数の桁で同時に使って、ほかの剰余でも最小の高さを一様に抑えられるか調べる。周期の予想は遷移の閉包か無限反例族で判定する。数個の $b$ に一致するだけの式は保留する。[全周期点の復元と既報](research-round-28/simplicial/Learn.md)から、一般のハミング非拡大写像で周期に入るまでの反復回数に二次の上界があるかも調べる。

## 優先順を変える条件

- [09の概素数円](review/numbers.md)は、篩の専門家が式(2)〜(4)の一様性を独立に確認できれば、発表候補を再選定する。外部定理の適用条件を一つずつ比較できる形にしておく。
- [10の回帰条件](output/open-math-os/problem10/README.md)は、全軌道で長い商の反復を強制する仕組みが出たら優先する。長い一軌道の記録更新だけでは判断を変えない。
- [08](review/words.md)と[15](review/geometry.md)では、外部の解決報告をまず検証する。重複を避け、短い符号や少数の平行線に対する鋭い境界を独立の問題として扱う。16では長さと面積の両方の検査を通る非凸な候補に絞る。
- 既存の主要結果に反例や直接の先行例が出たら、[品質基準](QUALITY.md)に従い、評価と要約の訂正を最優先にする。
