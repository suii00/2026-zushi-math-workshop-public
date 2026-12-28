# 第28巡　問題13と問題01の証明と検算

2026年12月28日。[第27巡](../research-round-27/README.md)の終点 `e385d9e` 以後の結果。問題13の[原問](https://dwest.web.illinois.edu/regs/foolsol.html)では、初期穴 $h$ から残る最大駒数を $F_h$、その全穴での最大を $F$ とする。指定根 $x$ で操作を許す最少手数 $m$ は別の量である。以下のリンク先に仮定、証明と再現方法を記す。AI による研究と検算で、人による査読と新規性の確定は済んでいない。

## 1　問題13　指定根の最少手数

$n$ 点の有限単純連結盤の独立数を $\alpha$、被覆数を $\tau=n-\alpha$ とし、$d=m-\tau$。[未解決の係数](../lean/edge-loss/Slope.md)は $1/\gamma=\sup d/n$ で、$\gamma=5$ は全ての指定根で $5d\le n$ と同値。

* **原問との接続。** [同じ盤を繰り返した一穴での極限](../lean/edge-loss/RepeatedArms.md)は三種類以下の局所手順の混合で決まる。[不足率の極限の上限がちょうど $1/\gamma$](../lean/edge-loss/PriceTransfer.md)。指定根だけに許した操作を、二つの価格と有限の道で扱える。各有限盤での $F$ の同じ上界を主張しない。
* **複数接続・コピー同士の辺。** [反復盤の一般定理](../lean/edge-loss/ReplicaFlow.md)で一穴の損失と指定根の手数の一次項を求めた。コピーの各配置の個数と、固定部では各点の収支だけを使う。型間の比率も任意である。[等差列上では誤差も最終周期的](../lean/edge-loss/ReplicaPeriod.md)で、全個数に対する最良定数と達成の有無が決まる。
* **付け根と腕の大きさを同時に増やす。** [各点に星を付ける定理](../lean/edge-loss/StarMatching.md)では、元の盤の点数以内の誤差で全ての初期穴の残数を一つの最大流で求められる。元の盤が $o(n)$ 点なら、辺削除で $n/9+o(n)$ を失う形の必要十分条件がある。
* **頂点ごとの置換。** [独立な群に置換したときの全初期穴](../lean/edge-loss/Blowup.md)では、元の次数より大きい群なら $F_h=\alpha$ か $\alpha-1$ を判別でき、全根で $d\le0$。森の次数による精密な十分条件に鋭い例がある。
* **二連結な平面二部グラフ。** [一辺の有無で変わる全初期穴の厳密値](../lean/edge-loss/DoubleHub.md)を求め、独立数を保つまま全ての穴で $2n/45+O(1)$ 駒を失う族を得た。
* **外側の形。** [固定した外側と複数の腕](../lean/edge-loss/ExteriorPrice.md)では一次項に影響するのは根への距離と、ある最短路の最初の辺が三角形に属するかだけ。[任意長の道を混ぜた場合](../lean/edge-loss/ArmDistance.md)の全価格と距離の閾値も求めた。[Lean での費用の転送](../lean/edge-loss/EdgeLoss/PriceTransfer.lean)は各手から全体の下界を導く部分。
* **異なる枝をまとめて処理。** [根の操作を八通りに束ねる方法](../lean/edge-loss/ThetaPatterns.md)は、閉路階数二以下とサボテンの混在を許す。親が空であり、各枝が二点以上なら、十三個を除いて五分の一の余裕を減らさずにまとめて付けられる。[指定点同士を橋でつなぐ操作](../lean/edge-loss/ThetaProducts.md)を任意回許しても七行で同じ保証があり、等号には必須の葉が必要になる。
* **根までの一本道。** [外からの要求と指定終点を同時に最適化](../lean/edge-loss/GreedyStem.md)するには、次の一文字だけを見てよい。必要な記憶は道の点数と同じビット数で、二状態を追加費用から見分けるのに最悪でフィボナッチ数から一を引いた文字数がかかる。[任意の盤に付けた道が十分長ければ](../lean/edge-loss/StemLimit.md)、道の端と一点短い道の端に穴を置く二つの通常手の問題に帰着し、二点延長で超過が一定になる。[二本の櫛を付けた木](../lean/edge-loss/CombDelay.md)では安定時期の上界に両方の偶奇で達し、頭部によらない一定の長さは存在しない。
* **最小反例と補修。** [最小反例で根が葉でなければ階数は根の次数の四倍以上](../lean/edge-loss/RestoredNeighbor.md)。さらに[根の両側が階数四以下の盤](../lean/edge-loss/JointArms.md)を解き、葉でない場合の最小反例は階数九以上となった。[片側だけの不等式の改良](../lean/edge-loss/PrivateArm.md)でさらに次数の五倍以上、従って階数十以上が必要。[葉の親を空にして階数四以下の成分につなぐ](../lean/edge-loss/LeafParent.md)ときの余裕の下界は $-1$ で鋭い。[非葉の接点](../lean/edge-loss/InnerContact.md)または[異なる親の二葉](../lean/edge-loss/DistinctParents.md)があれば零以上になる。[根の隣点を葉にする変換](../lean/edge-loss/MoveToLeaf.md)と[その形式証明](../lean/edge-loss/EdgeLoss/MoveToLeaf.lean)。[四点を追加する比較](../lean/edge-loss/ForkWitness.md)では、同じ盤を六個ずつ用いる形に全域の判定を絞れる。[星を重ねた木](../lean/edge-loss/StarRoot.md)では根の移動で最少手数がいくらでも増える。[根への複数の腕の追加](../lean/edge-loss/RootBundles.md)では外側を任意にしても五分の一の切り上げは全体で一度でよい。対象はクリークの積の族で入口の条件がある。[根を借りる局所補修](../lean/edge-loss/RootRepair.md)は衝突の本数と起点の重なりで最悪値を決めた。[複数の辺の一斉細分](../lean/edge-loss/StretchCost.md)にも適用条件がある。
* **閉路階数を制限しない族。** [プトレマイオスグラフ](../lean/edge-loss/Ptolemaic.md)の全根で $5d\le n-1$。境界の片側がクリークなら、もう片側の駒数を問わず二手で補修できる。[クリーク間の全結合による反復](../lean/edge-loss/CliqueProducts.md)では十二点以下の任意の盤も混ぜられる。
* **閉路階数四。** [全ての根で解決した](../lean/edge-loss/RankFourAll.md)。[全ての盤に使う19,916表](../lean/edge-loss/RankFourTables.md)にまとめた。[等号の根は必須の葉](../lean/edge-loss/PrivateCut.md)で、25点、35点で等号があり、一般の反例は閉路階数五以上に限る。[階数五のコア内の全根](../lean/edge-loss/RankFiveCore.md)でも上界が成り立つ。 [指定根がコア内の場合](../lean/edge-loss/RankFourInside.md)は木の本数と接点を制限しない。[コアの一点に木を集める場合](../lean/edge-loss/LongStation.md)、[入口から階数三の盤を使う表](../lean/edge-loss/RankThreeTables.md)も参照。根がコア外のときは[二つの接続先](../lean/edge-loss/PairedContacts.md)、[二葉の親が異なる場合](../lean/edge-loss/LeafParents.md)・[同じ場合](../lean/edge-loss/LeafTwins.md)・[葉と次数二の組](../lean/edge-loss/MixedLeaf.md)へ分けている。[次数二の接点の両隣からだけ辺を省く](../lean/edge-loss/CyclePair.md)と、階数を制限しない場合にも使える補修が得られる。[残りが二成分のとき](../lean/edge-loss/SplitPair.md)は、両接点の間を交互に跳んで手順をつなぐ。

## 2　問題13　原問の半分予想

最大マッチング数を $\nu$ とする。二点以上で $2F\ge\alpha$ を問う。差 $\tau-\nu\le2$ は第27巡までに解決した。

* **差三。** [三対の六点を含む十点以下の連結部分グラフがある場合](../lean/edge-loss/FourConnectors.md)を証明。[半径二以下](../lean/edge-loss/RadiusTwo.md)の残る二つの距離型を含む。[二対が隣接して最小接続に未被覆点が残る場合](../lean/edge-loss/OddArmSweep.md)と[内部の辺で完全被覆でき独立集合を交互に取れる場合](../lean/edge-loss/EvenArmSweep.md)は道の長さを制限しない。さらに[交互の向きが変わる場合](../lean/edge-loss/SwitchArmSweep.md)も解き、内部で完全被覆できる場合を終えた。[道外と組になる点が混在する場合](../lean/edge-loss/OuterArmSweep.md)も末尾の条件の下で解いた。[辞書順で道外の組を早める](../lean/edge-loss/PivotArmSweep.md)と末尾の条件も外れ、最小接続の一つに隣接二対があれば全て解決。[中央の対と二本の腕](../lean/edge-loss/PairAxis.md)は両腕を内部で完全被覆でき中央寄りの少なくとも一点が必須でない場合を含む。一般の差三は未解決。
* **差を固定しない場合。** [ある閉近傍が全対に触れる場合](../lean/edge-loss/InsideCentre.md)、[交互路でつながる場合](../lean/edge-loss/AlternatingTree.md)、[三角形で目標に付く場合](../lean/edge-loss/TriangleCover.md)、[異なる等号類の奇閉路に付く場合](../lean/edge-loss/OddClass.md)などに広がった。[同一の等号類に対が集中する場合](../lean/edge-loss/StrictHall.md)は一本だけを奇閉路に残す。[対の端を除いた盤が連結で、残りの被覆点から独立集合へ狭義 Hall がある場合](../lean/edge-loss/ConnectedStrict.md)、[狭義 Hall のまま残りの連結性を外す場合](../lean/edge-loss/OwnerArcs.md)、さらに[通常の Hall の等号部分が独立な辺だけの場合](../lean/edge-loss/RigidEdges.md)から[各成分が四点以下の場合](../lean/edge-loss/RigidFour.md)に拡張した。[全域道を持つ二部成分を一つ追加した場合](../lean/edge-loss/RigidPath.md)を経て、[任意個追加した場合](../lean/edge-loss/RigidPort.md)も解けた。[等号部分と対を通る成分間接続を両立する条件](../lean/edge-loss/PortArcs.md)もある。[等号部分の交互道を同時に取る補題](../lean/edge-loss/RigidRoutes.md)は手順への変換が残る。詳細な連結性や目標の条件は各定理を参照。
* **全ての初期穴。** [対の端を除いた残りが誘導マッチング](../lean/edge-loss/DisjointEdges.md)なら、差や成分数を制限せずに指定穴でも半分を残せる。[孤立点を混ぜる場合](../lean/edge-loss/MatchingCore.md)は、指定した孤立点の閉近傍から穴を選べる。
* **全域道。** [対の端を外した残りに全域道がある場合](../lean/edge-loss/TraceableKE.md)は二部性を外せる。元の盤の全域道だけでこの仮定を満たすとは限らない。
* **対の復元。** [同じ点に二対以上を加えても残数が減らない定理](../lean/edge-loss/PairInsertion.md)は初期穴を保ち、追加辺を問わない。一対の場合に破れる無限族もある。
* **マッチングの構造。** [指定集合に残せる未被覆点と誘導部分への制限](../lean/edge-loss/RestrictedMatching.md)、[被覆側の道の両端を独立集合に付ける方法](../lean/edge-loss/PathForest.md)はいずれも一般のグラフについての定理。これだけでは途中の得点を保証しない。
* **正確な最大残数。** [異なる完全二部グラフの接合](../lean/edge-loss/PetalHole.md)。道を束ねた木は[奇数長が全て三以上](../lean/edge-loss/OddSpider.md)ならフィボナッチ数による価格、[偶数長が全て六以上](../lean/edge-loss/EvenSpider.md)なら腕数の三による余りで、自由な穴と中心固定の両方を決めた。[長さ六以上の偶奇の混合](../lean/edge-loss/MixedSpider.md)でも両方の厳密値を得た。[腕数が多項式なら小数部分から周期が決まる](../lean/edge-loss/ArmRounding.md)。[二つの分岐点の木](../lean/edge-loss/TwoStars.md)では、整数の一次項を引いた残りに任意の最小周期を実現できる。[任意個の分岐点と中央の一点](../lean/edge-loss/ManyStars.md)では奇数の同長の腕を十分多数付けると、余りから追加の一駒を得る費用を読める。[任意本の櫛を束ねた場合](../lean/edge-loss/CombStars.md)は初期穴の自由が長い二本の除外に等しい。[枝の収支の帰納と組分けの Lean 検証](../lean/edge-loss/EdgeLoss/CombStars.lean)を付けた。

## 3　問題13　四角形と取り出しの順序

[取り出しの交換の必要十分条件](../lean/solitaire-gain/ExchangeCriterion.md)では、入出力が固定された手にどこまで実行条件を付けられるかを分類した。[手の回数だけから一周手順の存在を判定する定理](../lean/solitaire-gain/Balanced.md)では、任意の有限容量で取り出し順を保ち、各点の駒数の変動幅も同時に最小にできる。交換についての[Lean での中心となる同値](../lean/solitaire-gain/SolitaireGain/ExchangeCriterion.lean)も参照。[向かいの辺が橋である四角形](../lean/solitaire-gain/BridgeDelay.md)では、最初の合流時点の盤面を再現する方法に反例がある。二駒増そのものの例ではない。

[占有期間に必要な三点](../lean/solitaire-gain/TripleShadow.md)から、二駒増の判定には穴数の四次の点と辺で足りる。二点だけでは九穴で誤る。[共通隣点を四つ持つ対の制約](../lean/solitaire-gain/SquarePairs.md)から、穴数 $k$ 固定で最大閉路階数の最終直線は傾き $k-5$ か $k-4$。切片も含め $44k+24$ 点以下で決まる。

## 4　問題01　六山と非拡大写像

[空山を残す Circular Nim](../problems/01-circular-nim/notes.md)の $(1,b,1,h,1,h+d)$ で、手番側が負ける $b$ を調べる。解の有無だけの周期、有限の高さで打ち切った周期、上限を外した高さの周期を分ける。

* [差131までの解の存在](simplicial/Census.md)、[差101と104の高さ](simplicial/NextPair.md)、[二桁の加算](simplicial/Counter.md)、[三桁の読み出し](simplicial/Decode.md)、[差107、109、130の最小周期と差131の高さ591までの過渡](simplicial/Transient.md)。[差131の高さ592での倍化と594での88億行を超す過渡](simplicial/LongTransient.md)。[十六位相での読取りの最小数](simplicial/FourBits.md)を三方式で求めた。[同じ周期で四桁目の復元の最小次数が一、二、三と変わる](simplicial/Degree.md)。[一層で任意の初期境界を合流させる例](simplicial/Collapse.md)もある。[高さ42で初期境界を一ビット変えると三巡周期を生じる](simplicial/ThirdOrbit.md)が、ゲームそのものへの反例ではない。[高さ259までの各層で下位の入力を固定して全周期点を列挙](simplicial/Recurrent.md)した。[高さ260〜591の各層の周期点は二つ以下](simplicial/TwoStages.md)。
* [一般の差での解がある剰余](simplicial/Residues.md)、[三山の有限表から全ての大きな差への延長](simplicial/Strip.md)、[偶数差の下位十桁から解なしの周期への制約](simplicial/Gaps.md)、[道五山の中央の制約](simplicial/Anchors.md)、[道三山の反復と中央の上界への反例](simplicial/Reciprocity.md)、[打ち切った高さの周期に必要な因子](simplicial/VertexPeriod.md)、[その分布](simplicial/Spread.md)と[平均下界の改善](simplicial/MinusFour.md)と[対数の二乗の下界](simplicial/NegativePowers.md)、[逆像の帯と周期の因子](simplicial/InverseStrip.md)、[2冪より二小さい場合](simplicial/MinusTwo.md)、[奇数の差で下限を取る密度](simplicial/OddBoundary.md)。[道五山の証人の最上位桁と例外の上界](simplicial/Crossings.md)は多項式に沿う位置でも使える。[共通の1がないときの逆像と拡張の反例](simplicial/Disjoint.md)も得られた。[高さが非有界なら必要になる過去の相手](simplicial/PowerWindow.md)も複数の2冪で同時に制限した。
* [道三山の永久欠番の決定](simplicial/Moving.md)。正の偶数行では共通の一つを取り分け、永久欠番が確定してから動く値の個数で過渡と周期を抑える。[初期条件を変えた第768行](simplicial/Rotation.md)では127個の位置が回転する。[2冪に2を足した無限族](simplicial/PlusTwo.md)は通常の道三山の最小最終加法周期と道五山の十分先の全解が分かる。
* **独立した問題。** ハミング距離を増やさないブール写像で[初期点が周期上かどうかと最小周期を知るための厳密な評価回数](simplicial/Observation.md)。[周期点を一つ与えた全周期点の記述](simplicial/Learn.md)は評価回数が二次で必要十分。[Lean での中央値と二座標への帰着](../lean/problem01-circular-nim/Observation.lean)。[一ビットからの全軌道](simplicial/Changes.md)、[隣接する二周期への吸引](simplicial/Basin.md)も調べた。[単調な場合の過渡の上界](simplicial/Monotone.md)は個数保存で $k(n-k)$、個数保存を課さなくても二次の係数は $1/4$ で鋭い。[反転を含む比較交換回路](simplicial/Ternary.md)には既報の二入力の場合の上界を未定位置だけに適用でき、一つの固定点に全初期点が入るかは三値の反復で決まる。一般写像での下界が六山の回路でも実現するとは限らない。
