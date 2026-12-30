# 問題13　黄金比と一辺の削除

**第32巡の続編。** [全ての根で $11d+4\le3n$](../../research-round-32/matching/Odd.md)（二点以上）を得た。[数値の合成](../../research-round-32/matching/General.lean)、[一入力の圧縮に使う費用](../../research-round-32/counts/Price.lean)、[倍と半分の系の収支](../../research-round-32/counts/Parity.lean)をこのプロジェクトと同じ環境で個別に検証した。[最大マッチング数が被覆数に等しいときの二手順の和と $2d\le\tau$](../../research-round-32/matching/CoverPair.md)は有限表を用いた帰納法で示した。[根を除いた穴の回数から独立な代表を選ぶ判定](../../research-round-32/counts/Project.md)は第31巡の二流入定理を使う。[最大独立集合を保つ辺を自由に加えられる環状の族](../../research-round-32/counts/FullRing.md)では十本の手順を組み合わせる。[途中配置からの残数](../../research-round-32/verification/Occupied.md)と[その最良性](../../research-round-32/counter/Sharp.md)は手証明である。[まとめて追試できる](../../research-round-32/Verify.md)が、これらの全体はこの Lean プロジェクトのビルド対象に含まれない。

**第31巡の続編。** [任意の枝の最大差](../../research-round-31/arms/Gap.md)、[二収支を一手順で抑える射影](../../research-round-31/arms/Handle.md)、[指定穴とマッチング](../../research-round-31/matching/Deficiency.md)の一部を、このプロジェクトのツールチェーンで[個別に検証した](../../research-round-31/Verify.md)。[複数中継点](../../research-round-31/cycles/Branches.md)、[等号サボテンの分類](../../research-round-31/extreme/Critical.md)、[任意個の細分](../../research-round-31/arms/Simultaneous.md)は計算機援用証明。$\gamma=5$ は未解決。

[第21巡の原稿](../../research-round-21/solitaire/README.md)の検証。Lean 4.37.0-rc1 と Mathlib の版を固定した。初回は依存物の取得が必要になる。このディレクトリから次を実行する。

~~~sh
lake exe cache get
lake --fail-level=warning build
lake env lean -DwarningAsError=true EdgeLoss.lean | diff -u axioms.log -
~~~

最後の差分が空なら、[274件の依存公理の記録](axioms.log)と一致する。使うのは `propext`、`Classical.choice`、`Quot.sound` のみ。Lean の実数対数は 0 にも値を持つため、分子と分母の正値性を `ed_bits`、`class_bits`、`connected_bits` で別に確認する。

カーネルで再検査するには次を実行する。対象は入口 `EdgeLoss` 一件とその配下の142モジュール。各モジュールが読み込んだ環境に対して、そのモジュールの宣言を再生する。Mathlib 自体を一から再検査する操作は含まない。

[自動検証の edge-loss ジョブ](../../.github/workflows/verify.yml)では、上記のビルドと公理の照合に加え、全モジュールを一件ずつ再生する。新しいファイルがビルドから漏れると、対応するオブジェクトを読み込めず検査が失敗する。Lean の版を変えるときは [Linux x64 用アーカイブの SHA-256](https://github.com/leanprover/lean4/releases/expanded_assets/v4.37.0-rc1) も更新する。Mathlib のキャッシュは固定した依存関係で取得し、圧縮ファイル用に作った一時ディレクトリだけを片付ける。

~~~sh
LEAN_NUM_THREADS=2 lake env lean -s65536 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" --verbose EdgeLoss
~~~

一括再生では LeanChecker が対象ごとのタスクをまとめて起動する。CI では同時に保持する環境を減らすため、Git 管理下のファイルから対象を選び、[同じ検査関数を一件ずつ呼ぶ](replay_one.lean)。入口の `EdgeLoss` も単独で再生する。各プロセスが成功後に出力した名前と対象一覧を照合する。手元で一件だけ試すには次を実行する。

~~~sh
REPLAY_MODULE=EdgeLoss.DenseTarget lake env lean -s65536 -DwarningAsError=true replay_one.lean
~~~

[固定した二つの損失幅での振動](AllExponent.md)の第6節では、個数比の漸近式を仮定し、[集積区間と収束判定](EdgeLoss/Profile.lean)を証明した。以下の主定理とは仮定の範囲が異なる。

## 主定理

[Game](EdgeLoss/Game.lean) で、二つの隣り合う駒の一方が他方を飛び越えて穴に入る操作を定義した。最初の穴の位置と手順は自由で、跳べなくなった時点の駒数の最大値を使う。手前と着地点が隣り合っていてもよい。

[Main](EdgeLoss/Main.lean) の `EdgeLoss.main` は全単純グラフの同型類、`connected_main` は連結な同型類を分母に使う。いずれも削除前後が連結で、残せる最大駒数が少なくとも固定した正整数 k だけ減る辺が存在する同型類を分子にする。

$$
\log_2 \frac{\mathrm{ED}_k(n)}{i(n)} + n\log_\varphi n = O_k(n).
$$

`ed_bits` は十分大きい n で分子が正であることも証明する。[Maximum](EdgeLoss/Maximum.lean) の `maximum_theta` は同じ構成で k を ⌊n/100⌋ に増やし、可能な最大損失が Θ(n) となることを示す。原稿の定理1の三つの結論を含む。

**続編の主結果。** [一駒以上失う全ての同型類での振動](Oscillation.md)（[英語稿](../../output/pdf/oscillation.pdf)）では、$k=1$ でこの $O(n)$ の項を周期関数で決定した。手証明と有限証明を含む。[全域木を選ぶ交換不等式](Forced.md)、[木に駒を送る帰納段階](TreeWords.md)、[手順の検査と実際の跳躍との対応](TreeReplay.md)、[全 51,637 組での追試と四つの境界例](TreeCertificates.md)などを Lean で確認した。$k\ge2$ については [六点ずつの木による下界](Six.md)がある。

### 続編の証明と形式化の境界

- **[二本腕から外れる場合](SecondShape.md)** に、例外のほぼ全てが三本腕に集中すると示した。[指数の範囲](EdgeLoss/SecondShape.lean)は Lean で検証し、[十二点の検査](check_second_shape.cpp)と木の補給を使う分類は別に行った。[どちらの形でもない不足盤](ThirdShape.md)は、次数の境目を動かしても二進対数の誤差 $O((\log n)^2)$ で数えられる。[二形の外の相対式](ThirdRelative.md)では、低点が入口の一つ前に接する項が必要である。閾値 $n^{3/4}$ で二つの項の混合比が変化する位置を求めた。[一つの盤から両方の形へ戻る場合](MixedShape.md)は、低点にできる四閉路の二辺で損をする。[その個数の補正](SquareTerm.md)は二点少ない不足盤の数で表せる。[十八点の例](SquareExamples.md)には損失辺が三本と四本の両方がある。
- **[二つ目の振動](SecondWave.md)** は、黄金比の位相の極限を固定しても損失盤数と不達盤数の比に残る。道が偶数長の場合に、対数の二乗の項の集積点と偶数長ごとに一つ選ぶ場合の密度を求めた。[奇数長での四つの範囲](OddWave.md)では、[二項分布の境目](OddWindow.md)で実数の集積点全体が下に有界でなくなる。[境目への近付き方](OddSide.md)では、最初の境目で集積区間が広がる距離の先頭係数を決めた。[次数の個数の分散](CountVariance.md)と選び方による平均のずれの有限評価を [Lean](EdgeLoss/CountVariance.lean) で検証した。[ランダムグラフの既知の結果との関係](PriorWave.md)を整理し、[相対エントロピーを使う評価](EdgeLoss/SelectEntropy.lean)も形式化した。
- [全位相の個数と本数分布](AllPhases.md)（[英語稿](../../output/pdf/loss-counts.pdf)）は整数境界でも相対誤差と全変動距離が $O(1/\sqrt n)$ になる。[指定された交差数の条件付き確率](EdgeLoss/SupplyHarris.lean)と[二因子の積評価](EdgeLoss/ReadTwo.lean)は有限集合上の Lean 証明である。非同型数への換算、漸近評価と[本数の分散](Flux.md)は手証明を含む。[二本の確率と分散の訂正](ForcedPair.md)では、道が偶数長のときの入口の交換を数えた。[必須点の次数のずれ](MarkedShift.md)で二本の確率の次の項を求めた。[Lean](EdgeLoss/MarkedShift.lean) で二項分布の有限評価と条件付き平均への変形を検証した。
- [六段ずつ節約するために交換が必要な枝の数](ArmBarrier.md)では、元の最大独立集合が一意でも、損失数に比例する本数の枝で目標を替える必要がある。局所得点表と必要な本数の計算を [Lean](EdgeLoss/ArmBarrier.lean) で検証した。
- [密な部分で最後の駒の位置を全て指定する](DenseTarget.md)。任意の短い要求列の実行と合わせて [Lean](EdgeLoss/DenseTarget.lean) で検証した。
- **[頂点数と損失幅を同時に増やすときの個数](Joint.md)**。$k\to\infty,\ k=o(n)$ なら、一駒以上失える盤のうち $k$ 駒以上失える割合は $2^{-(\gamma+o(1))kn}$。$\gamma$ は次の極限と同じ。
- **[損失幅で割った指数の極限が存在する](Slope.md)**。$-\log_\varphi\Theta_k/k$ の極限は、根付きグラフ一つの手数から作る比の下限である。[交互道と分岐で得た範囲](ForkThird.md)を経て、[第32巡で $11/3\le\gamma\le5$](../../research-round-32/matching/Odd.md)。$\gamma=5$ は未解決。[層の比較と極限の導出](EdgeLoss/Slope.lean)を Lean で検証した。単閉路グラフでの条件 $5d(A,x)\le |A|$ は、[閉路長五までの 1-port 閉包](UnicyclicCost.md)を経て[全ての閉路長と全ての指定点](UnicyclicAll.md)で証明し、さらに[五点の四角形の枝を除けば $5d(A,x)\le |A|-1$ となることと二閉路十五点での新たな等号例](UnicyclicSharp.md)を示した。この十五点盤を[二分木に沿って拡張すると、等号例が点数に対して指数的に増える](BinarySquares.md)。[その二本だけを使う厳密式](BinaryFans.md)から、偶数 $k$ で $\Theta_k\ge\varphi^{1-5k}$、奇数 $k\ge3$ で $\Theta_k\ge2\varphi^{-5k-2}$ を得た。[二十六点の木の構成](BlockCost.md)を経て、[木での最大値を全ての位数で決定](TreeOptimal.md)した。$\max d=\lfloor(6n-1)/31\rfloor$ であり、木に限った極限は $31/6$ である。
- [森にするために取り除く最少頂点数](Feedback.md)が $a$ なら $31d\le6n-1+62a$。特に $310a\le n+5$ の全ての盤で $5d\le n$ となる。[この点数を制限した頭部の極限](FeedbackSlope.md)は二種類までの成分の凸結合で表せる。$a=o(k)$ では木と同じ $31/6$ になる。
- [十五点以下の全ての連結盤の有限検査](FifteenAll.md)では、五点の一例と十五点の二例だけが等号となる。[三例の照合](check_fifteen.py)では十五点の九手を本文と C++ の両方の番号で再生する。
- [五点の節に二つ以上の子を付け、さらに任意の辺を加えた場合](SquareExtensions.md)も、元の根で $5d\le n$ である。任意の独立集合を指定し、その部分集合に到達する手順を使う。さらに[この範囲で等号を保つ辺の全分類](SquareEquality.md)を得た。
- [五点の四角形の枝で全点を重なりなく覆える場合](SquareFactor.md)は、独立数が頂点数の五分の三なら、節間の辺と根を自由にしても上界と等号の分類が成り立つ。
- [独立集合の外の各点に、集合内の隣点を二つずつ重ならずに割り当てられる盤](StarCover.md)では、指定した集合の中だけに駒を残しても $d/n<7/39$ となる。[各クリークに独立な代表を指定し、残りが連結な分割](CliqueCover.md)では $6d\le n-2$。指定による手数の増分が点数に比例する例も得た。[代表のほかに独立な点を加えてつなぐ](CliqueLinks.md)と $5d\le n$ で、[等号は五点の一例に限る](CliqueRigidity.md)。[独立な点をクリークの互いに素な和に替えても](ClusterStars.md)上界は保たれる。
- [二部のどちらか一方に終点を制限する費用](ColorCost.md)は、完全マッチングを持つ最大次数三の木でも、二色のうち手数の少ない方で最悪 $\Theta(\varphi^n)$ となる。[最大独立集合を自由に選び、その部分集合で終わる場合](Extendible.md)は木での超過が $\lfloor(n-1)/4\rfloor$ 以下で、[分岐点が一つの木](ExtendibleSpider.md)により漸近係数 $1/4$ は最良となる。
- [二閉路サボテン](CactusTwo.md)と [θ 型](Theta.md)に分けると、閉路階数 2 の全ての連結グラフで、根の位置によらず $5d\le n$ となる。[閉路階数 3 の全ての連結グラフ](Tricyclic.md)でも $5d\le n$ が成り立つ。さらに[階数三以下の共通表](RankThreeTables.md)と三手の挿入により、[階数四で根が 2-コア上にあれば](RankFourInside.md)任意の付属木で $5d\le n$ が成り立つ。[階数四の二連結ブロックの核](RankFourKernels.md)は十七種類で、六種類は任意の付属木で上界が成り立つ。[盤全体が二連結で階数四なら](RankFourStretch.md)、全十七種類の任意の細分で $5d\le n-1$ かつ $d\le10$ となる。さらに[階数四で葉のない全連結盤](RankFourLeafless.md)を網羅した。U と跳躍で同じ上界を得るための U の回数は、[二回必要な例](TwoU.md)があり、常に二回以内で足りる。[深さ優先探索の木を使う](LeafBound.md)と、根以外の葉の数 $\ell$ と閉路階数 $\beta$ から二点以上の任意の連結盤で $d\le3(\ell-1)+5\beta$ を得る。さらに[階数四で葉が一枚なら反例は 64 点まで](RankFourLeaves.md)に限る。[任意の細分を覆うための分割の正しさ](StretchCover.md)を Lean で確認した。[根を保って任意の二点間に一本の道を加える](EarThree.md)と $d$ は高々 3 増える。[道の跳躍列を Lean で証明し、両端を 24 通りに分けて検査した](EarAudit.md)。[一度だけ使い、飛び越した点が最後も空く辺](Stretch.md)は、同時に偶数点ずつ延ばしても手順から得る $d$ の上界を保てる。サボテンで根が葉でなければ $5d\le n-1$ まで示した。二つの分岐点の間に[何本の道を並べても](ParallelPaths.md)、核に木を付けた任意の盤で $5d\le n$ が成り立つ。
- [各辺に六点以上を入れて細分したグラフ](CactusEars.md)では、細分前のグラフの閉路数や重なりに制限を付けず、全ての根で $5d\le n-1$ を得た。[任意のサボテン](CactusAll.md)では $5d\le n$ が成り立ち、等号には根が葉で全ての最大独立集合に属することが必要。サボテンに六内点以上の道を自由に足しても元の点を根とすれば上界を保つ。
- [各ブロック内の次数が三以下なら](BlockDegree.md)任意の根で $3d\le n$。初期穴を指定しても $3(\alpha-F_x)\le n+5$ が成り立ち、定数 5 は葉なら 3、切断点か次数三の点なら 4 にできる。[一般の場合にも補正 $2b$ で拡張した](BlockCharge.md)。$b$ は同一成分に四つ以上の隣点を持つ挿入の最多回数で、閉路階数の三分の一以下。
- [複数の分岐点を空けて終える方法](BranchingCactus.md)で、ある最小被覆の一部を除いた各成分がサボテンで、その各成分を縮約した全域木で除いた点が全て次数三以上なら、任意の根で $5d\le n$。次数二では空ける条件が強すぎる九点の木がある。
- [木と四角形を混ぜた二本の枝](MixedFans.md)で奇数 $k$ の下界も $\Theta_k\ge\varphi^{-5k}$ に改善した。さらに[五十点の枝を使う](EvenFans.md)と、$k\ge10$ なら偶奇によらず $\Theta_k\ge\varphi^{1-5k}$。木に限っても $k\ge5$ なら指数は高々 $5k+\lfloor(k+1)/6\rfloor$。
- [偶数の超過で等号となる四本腕の例](EvenSquares.md)は五十点から十点刻みで得られる。[サボテンで等号となる点数](CactusOrder.md)はこれと $n\equiv5\pmod{10}$ で尽きる。[閉路数 $\beta$ を数えると、サボテンで $31d\le 6n+2\beta-1$](CactusRank.md)。閉路数を固定しても等号が無限にあり、サボテンの頭部で閉路上限と幅の比が $b$ に近付く場合の係数は $\max\{5,31/6-b/3\}$。[幅ごとの指数の誤差も上下とも定数に収まる](CactusPrice.md)。さらに[全域部分グラフとの費用比較](SpanningPrice.md)により、制限なしで最大費用を達成するどの頭部も、森にするには少なくとも $\lceil(k-54)/62\rceil$ 点の削除が要る。
- [サボテンの点数と閉路数の上限を指定した最大超過](CactusParity.md)は偶数点での上界を別に検査して決めた。[Lean の算術](EdgeLoss/CactusRank.lean)はグラフの上界と構成を仮定し、整数パラメータの選択と最大値公式を検証する。さらに、[五十点の等号例は根付き同型を除き一つに限られる](CactusUnique.md)。閉路数をちょうど $a$ とした最大値も [$2a<n\le5a$](CactusDense.md) と [$n>5a$](CactusExact.md) に分けて全て決めた。後者で上限指定の場合から最大値が下がるのは二系列である。
- [三つのサボテンを四辺でつなぐ場合](TricyclicContact.md)にも、指定した接点から橋の道を経て根に入れば $5d\le n$。$K_4$ の細分で分岐点の隣から入る例を含む。[一方から任意本の辺を引く](ContactSets.md)と、細分しない辺の端から入る例も得る。[両端のどちらを除いても連結サボテンになる盤に道を加える](DistantPath.md)と、その両端から二辺以上離れた内点から橋の道に進んでもよい。[両端が一致する閉路を追加する場合](LoopPath.md)は、付け根から橋だけでサボテンの森を残す削除点に至れればよい。[木の三つの接点](ThreeContacts.md)では、根に近い側の接点が一つなら必須性の仮定は要らない。[両側とも接点の数を制限しない場合](WideContacts.md)は、遠い根を避けられるか、[遠い側の付属部分が二点以上](PeelContact.md)であればよい。さらに[指定根と隣の一点を削除してサボテンの森になれば](AdjacentDeletion.md)、残る成分数も接点数も問わない。
- [サボテンの森に一点を加えた場合](CactusApex.md)には、その点か、そこから橋を一本渡った点を根とすれば $5d\le n$ である。[橋だけを何本渡っても](CactusStems.md)同じ上界が残る。[閉路上でも追加点の隣点なら](CactusCross.md)根にできる。追加点を避ける最大独立集合があれば、[根を含む閉路上の点から橋だけで追加点の隣点に至る場合](CactusEntry.md)も成り立つ。さらに[途中の閉路の長さも個数も任意](CactusRoutes.md)とした。この段階で未解決の根は、追加点に非隣接で、削除後の盤で必須の葉に限られた。[橋だけで二つの接点に至れば](CactusFork.md)必須の葉でもよい。特に独立数を保って一点を除き森になるなら全ての根を扱える。[追加点から根の成分に入る最初の辺が橋](CactusGraft.md)なら、追加点が必須でも、その先の閉路に制限はない。[追加点を避けられる場合](CactusMeeting.md)は、根の成分内の二接点が橋だけで結ばれるか、二接点を分ける閉路が全て長さ 19 以上でもよい。その間に[三角形](CactusSeparation.md)と[四閉路](CactusFourMarks.md)を何個でも許せる。さらに[閉路長の制限を外し](CactusOptional.md)、独立数を保って一点を除くとサボテンの森になる場合を全ての根で解決した。[二成分以上に分かれる場合](CactusDetached.md)は独立数が下がってもよい。[一点を除くと森になる場合](CactusWood.md)も全根で成立する。[離れた五接点を切り出す方法](CactusLinked.md)では途中の閉路も許す。[射影の間に十分な長さの弧がある場合](CactusWideMarks.md)は選んだ接点も閉路上でよい。[サボテン上に内点六個以上の道を加えても](CactusCorridor.md)、各内点にサボテンを付けたまま元の根での上界を示せる。
- [木の何点かを新しい一点に結ぶ場合](ThetaBranch.md)は、根が新しい点またはそこに付けた木の点なら、閉路の数によらず $5d\le n$ である。
- [根を除いた各成分が十二点以下なら](SmallFans.md)、十分大きな $k$ で正規化費用を最大にするのは四角形の枝 $k+1$ 本だけ。次点は $1/\varphi$ 倍。[八通りの巡回組の局所補題自体は任意の点数の木と単閉路成分に広がる](UnicyclicSharp.md)。
- [頂点境界で切り離して不足を比較](CutSpacing.md)すると、$\frac52 k-O(\log k)\le-\log_\varphi\Theta_k\le5k+4$。個数への適用では $n$ の後に $k$ を大きくする。
- [三駒以上を失う盤の上界](Save8.md)を[分岐点に付く葉を外す方法](Save9.md)と[短い要求を親に渡す方法](Save10.md)、さらに[枝どうしで駒を渡す方法](Save11.md)で強めた。[十七点の木による下界](Seventeen.md)と合わせると一駒以上失う盤の中で $2^{-11n+o(n)}$ である。二駒との指数差は 5 であり、六点ずつ増える予想には反例となる。[二か所で任意の偶数本の腕を束ねる](TwoCentres.md)と全ての固定 $k\ge3$ でこの予想を棄却できる。[Lean で 144 状態の遷移と不変式を確認した](EdgeLoss/TwoCentres.lean)。[群を増やす構成](FansFull.md)では $\lceil16k/3\rceil+1$ 点で足りる。[四角形を並べて](SquareFan.md) $5k+6$ 点にもできる。[四角形の枝で四つの操作を代行する](SquareSupply.md)と、ほかの枝も混ぜた場合の極限費用を求められる。[木の一枝](TreeCost.md)では、付け根を埋める手を除くと独立数までの手数に対する超過は頂点数の五分の一未満に収まる。[十九点の道を末端に持つ場合](Tail12.md)は、[葉が何枚付いても](Caterpillar12.md)条件付きで十二段まで進む。[末端で葉が二枚までなら](Fork12.md)腕の長さは任意でよい。[根からの最長の道の外に二十点以上ある場合](Height20.md)は、駒を省略せず十二段に届く。一般部は手証明で、二駒を省略できる場合の木の手順を C++ で検査した。[枝どうしの受渡しとその費用](EdgeLoss/Transfers.lean)を Lean で確認した。
- [有界な頭部と道での二駒不足の個数](PathPrice.md)には、持ち上げの等号が三段続いたときの[逆向きの手の制約](EdgeLoss/ThreeLifts.lean)を使う。[遠端に一辺を足しても一駒しか増えない条件](PairProjection.md)は実際の手順を道に沿って読み直し、[余分な往復を消す補題](EdgeLoss/Projection.lean)を Lean で確認した。[複数の最短路がある場合](Routes.md)は、要求を分けて使う道を切り替える。[満杯に戻す費用](EdgeLoss/Routes.lean)も Lean で確認した。
- [長い道を付けた固定頭部の極限費用](FinitePrice.md)は、目標も初期穴も動かして最小化しても $\mathbb Z[\varphi]$ に入り、有限の手続きで決まる。
- [任意の固定した損失幅](AllK.md)で $\mathrm{ED}_k(n)=(n\log_\varphi n+O_k(n))A_k(n)$。典型的な損失辺を消した盤の分布も、不足する盤の一様分布と全変動距離で比較できる。
- [二駒以上失う辺が二本以上ある盤](PairCases.md)の同型類数は、一点小さくそのような辺が一本以上ある盤の個数の $1/2+O(1/\log n)$ 倍である。[標識付きでは係数がさらに $n$ 倍](PairMoments.md)であり、どちらも固定次数のモーメントと分散まで相対誤差で求められる。
- [二種類の頭部が交替する整数](Switch2.md)はフィボナッチ数と独立集合の期待個数から決まる。交替位置でも両方の比率が固定した正数を超える添字の密度は 0 である。
- [二駒損失の近道が効く最後の一点](Shortcuts2.md)では、道の上の境界とその点からの接続先の次数分布を使って、形別の個数の相対誤差を $O(n^{-1/2})$ にした。
- [二駒以上を失う辺が二本以上ある確率](Unique2.md)は、一本以上ある盤の中でも指数的に小さい。[二駒不足での形の例外](RareShape.md)も相対誤差で数えられる。[二本目の確率と本数の分散](DoubleExponent.md)はいずれも [切断条件の精密化](SmallCut.md)により $2^{-n+O((\log n)^2)}$ になる。[複数の辺を持つ盤の構成](Several2.md)で、本数と損失幅を固定して確率の下界も得た。[実際の手順](Inserted2.md)により両方をちょうど指定できる。[一つ小さい盤との個数比](Consecutive2.md)を使うと、二本の下界を $n2^{L-n}$ の任意の定数倍より大きくできる部分列がある。
- [二駒不足の形別の相対近似](Relative2.md)では、木の形だけを取り出すと六点少ない一駒不足の盤とほぼ一対一になる。二駒以上を失える盤は、二駒以上不足する盤の $n\log_\varphi n+O(n)$ 倍である。
- [二駒損失の典型的な端部は二種類](Rigidity2.md)で、どちらでも損失はちょうど二駒となる。[二駒での指数六の決定](Save6.md)は [従来の指数四の上界](Save4.md)を強めた。手証明と C++ の有限検査による。[深さの和の最小性による交換の補題](MinDepth.md)は Lean で証明し、深さの条件を一段緩めた反例も調べた。[二つの補給費用の定数項までの上界](Prices6.md)では要求語の評価を入力とする整数の帰納を形式化した。[FirstTail](EdgeLoss/FirstTail.lean) は二駒の条件付き頻度が最終的に $2^{-n}$ 以下になることを仮定して、二駒から最大損失までの一様な結論を検証する。35 駒以上についてはその仮定は不要である。
- [一辺削除で増える幅を二駒に抑える](Reverse.md)比較と、[小さくした二目標から元の盤に戻す](TargetRepair.md)部分は [Lean](EdgeLoss/TargetRepair.lean) で検証した。[二駒増える盤の数の下界](ReverseLower.md)には八点の頭部を使う。[十一点までの検査](ReverseHeads.md)では、頭部内の削除に対してこの正規化費用が最大になる。[任意の点数での最適化](ReverseCut.md)も有限の探索に帰着でき、[根で分岐する場合の評価](Four.md)で上限が $\varphi^{-4}$ 以下と分かる。
- [マッチング辺に外から二点や三点を付ける場合](Absorb.md)は、両端が一度でも異なる占有になるかを調べ、元の途中得点を保って追加駒を消せる。
- [二部盤で一方の側の三分の一に等しくなる指定穴を分類](SingleSharp.md)。[三分の一の英語稿](../../output/pdf/fixed-hole.pdf)第3節で六点以下の分類も手で示した。[読み方と追試](../../research-round-22/solitaire/README.md)。
- [指定穴で独立集合の隣だけを使う下界](NeighbourLoss.md)は任意の独立集合 $P$ に対して $F_h\ge |P|-b(N(P))$。特に最大マッチング数を $\nu$ とすると $F_h\ge\alpha-\nu$。[Lean](EdgeLoss/NeighbourLoss.lean) は準備後の応答、Hall の定理からの帰着、指数の係数の算術を検証する。
- [未被覆点を葉にする方法](MatchedLeaves.md)で $9(\alpha-F)\le5\nu+15t+3$。一成分では $9d\le5\nu+15t$。[Lean](EdgeLoss/MatchedLeaves.lean) は追加葉の割当てと数値の結合を検証する。
- [木で未被覆点を下に送る](WeightedGap.md)と $4d\le3(n-\alpha)$、有限盤では $17(\alpha-F)+7\le6n$。等号は四角形に限る。[Lean](EdgeLoss/WeightedGap.lean) で割当先の深さの最小化と数値の結合を検証した。
- [マッチングに入る目標の重みを増やす](Ninth.md)と $6d\le4\nu+5t$、有限盤では $29(\alpha-F)+10\le10n$。$t>0$ で $3\alpha\ge4\nu+5t-7$ なら半分を保証する。
- [特別な対での長さ三の増加路を除く](Alternating.md)と $6d\le4(n-\alpha)+\lfloor t/2\rfloor$、有限盤では $53(\alpha-F)+6\le18n$。[Lean](EdgeLoss/Alternating.lean) では未被覆点の制約、追加の加点を使う対の個数と係数の計算を検証した。
- [交互道が二方向から届く場合を区別する](Active.md)と $16d\le11(n-\alpha)$、有限盤では $65(\alpha-F)+10\le22n$。[Lean](EdgeLoss/Active.lean) ではマッチングの交換、同時に未被覆となる二点の共通隣点の補題、係数の算術を検証した。
- **[第31巡のマッチングの不足数](../../research-round-31/matching/Deficiency.md)**。指定一穴・隣接二穴のいずれからでも $n-2\nu$ 駒以上を残せる。任意の非空真部分集合の穴にも、全点が空の奇成分の補正で拡張する。二点以上で $d+1\le2\nu-\tau$、$4215d+1602\le1204n$。[数値の合成](../../research-round-31/matching/Deficiency.lean)だけを Lean 4.37.0-rc1 で確認した。[全ての König–Egerváry グラフでの $4d\le n-1$](../../research-round-31/matching/Quarter.md) は別の計算機援用証明である。
- **[指定根での等号の全分類](../../research-round-29/half/TwinEnd.md)**。二点以上で $2d=\alpha-1$ は二点の盤と四角形に葉を一枚付けた盤の葉根だけ。それ以外では $4215d+2806\le1204n$。等号の分類には手証明を使う。根に付ける木は[全基盤に共通する七候補](../../research-round-29/rank/MinimalTrees.md)で足り、これが最少である。
- **[一穴と二穴の対を使う第29巡の下限](../../research-round-29/paired/Paired.md)**。根付き連結盤で $n\ge2$、$d=m+\alpha-n$ とすると、全ての根で $2d+1\le\alpha$。これと $d\le\nu$、次項の枝の費用から $4218d+1602\le1205n$ が従う。[公開証明の再検証](../solitaire-half-audit/README.md)と[指定根への移植](../../research-round-29/paired/Transfer.lean)は Lean 4.38.0-rc2 を使い、このディレクトリのビルドとは別に行う。後者の `charge` は既存の二つの不等式を仮定する。[各盤で一つの根を選ぶ同値](../../research-round-29/spectrum/Separate.md)と[手数制限・固定価格による同値](../../research-round-29/spectrum/Budget.md)も得た。
- **[通常の対の数に比例する余裕](Margin.md)** と[枝の同時の費用](ChargeSides.md)。根付き連結盤では $n\ge2$ なら $3d+2\le n$。最小頂点被覆数を $\tau$、最大マッチング数を $\nu$ とすると、[根での加点](Origin.md)の改良により二点以上で $1806d+(2\nu-\tau)+397\le1204\tau$。[根を除いた成分ごとの増分](CutResidual.md)も得た。[新しい係数の算術](EdgeLoss/ChargeSides.lean)は Lean。木の帰納には C++ の有限検査を使う。[Lean](EdgeLoss/Margin.lean) では手順の射影と不等式の結合を検証した。
- **[分岐を使う一般の上界](ForkThird.md)** は $6d\le4(n-\alpha)$、$3d\le n$、二点以上で $3(\alpha-F)+1\le n$。$3\alpha\ge4(n-\alpha)-4$ なら $2F\ge\alpha$。[Lean](EdgeLoss/Fork.lean) は異なる道での同時未被覆からの帰結と係数の算術を検証する。[根の位置を使う](StrictThird.md)と $3d+1\le n$。[Lean](EdgeLoss/StrictThird.lean) では葉の射影と成分内の手順も検証した。[一点に集めた盤での射影](EdgeLoss/Margin.lean)は、各成分の手数を合計しても全体の費用を超えないことを示す。
- **[任意の連結盤、任意の指定穴で $3F_h\ge\alpha$](PairThird.md)**（二点以上）。指定穴では最良。[三駒差が出る最小の木](FixedHole.md)は八点。[隣接する穴による差](HoleChain.md)は最大次数三の木でも点数の三分の一に漸近する。[穴を除くと二点以上の成分が二つ以上残る場合](CuttingHole.md)は $6(\alpha-F_h)\le4(n-\alpha)+4$ で、4 は最良。[葉と隣点を除くと分かれる場合](AdjacentCut.md)には葉を穴として $3(\alpha-F_h)\le n$。割当を持つ駒どうしの辺が互いに端点を共有しない場合まで広げ、初期穴による一駒差を解消。
- **[全ての連結盤で $3F\ge\alpha$](OneThird.md)**（二点以上）。指定穴でも $3F_h\ge\alpha-1$。途中局面で片側の駒と割当のある穴を合わせて三分の一を残す。盤全体の二部性は不要で、途中局面の係数は最良。
- [二部盤の任意の局面で、片側の駒とそこに割り当てた穴の三分の一を残す](BipartiteState.md)。各成分に一穴あればよく、木の有限表を使わない。五点で等号。
- **[全ての連結盤で $4F\ge\alpha$](Quarter.md)**（二点以上）。指定穴でも $4F_h\ge\alpha-1$。準備で割り当てた穴のある成分と満杯の成分で別の色を数える。孤立駒の個数を保つ部分は [Lean](EdgeLoss/Isolated.lean)。
- **[全ての連結盤で $5F\ge\alpha$](OccupiedThree.md)**（二点以上）。指定穴でも $5F_h\ge\alpha-1$。占有部分が二部なら、そこからその独立数の三分の一を残せ、この途中局面での係数は最良。
- **[全ての連結盤で $13F\ge2\alpha$](Occupied.md)**（二点以上）。指定穴でも $13F_h\ge2\alpha-2$。占有部分が二部なら、そこからその独立数の四分の一を残せる。
- [穴を非自明成分の先にも送る](Through.md)と、最大独立集合の点数以上の駒を保ったまま、占有部分が二部の局面へ進める。初期穴指定なら一駒差まで許す。穴を送る手順と、準備後に各部の下界を使う部分は Lean。
- [途中局面からの占有成分数の半分](Components.md)と、初期穴を問わず距離三以上の点集合の半分。どちらも四点の道で鋭い。
- [目標内に一つずつ隣点を持つ場合](Private.md)は初期穴を指定しても半分に届く。最大独立集合の外にあるクリークどうしは自由につなげる。
- [割当のない隣接駒二つを一組にする](Unassigned.md)と終局までの減点を一点軽くできる。十点の木で最良。
- [マッチング数と最小頂点被覆数の差で補正する](MatchingGap.md)と、$t=n-\alpha-\nu\ge1$ で $2F\ge\alpha-5t+3$。目標の外にある $t$ 本の辺を含めて木を根付ける。
- [最小被覆を全て覆う最大マッチング](CoverMatch.md)は目標の外同士をちょうど $n-\alpha-\nu$ 本の辺で結ぶ。[Lean](EdgeLoss/CoverMatch.lean) でその分解と本数の最小性を検証した。
- **[最小頂点被覆数と最大マッチング数の差が二以下の全連結盤で半分を保証](AllTwoGaps.md)**（二点以上）。反例ならどの内部辺でも手順をつなげないという条件を、反対側の一つ前の表で調べる。最終の $133\times207$ 通りで全て結合できる。二点までの削除で二部グラフになる場合を含む。 差三でも[三対の六点が連結](ConnectedPairs.md)か、[三対全てに接する一点がある](ThreePairHub.md)なら半分に届く。[追加が一点まで](TwoMarks.md)に続き、[追加が二点まで](SplitJoin.md)なら半分に届く。さらに[被覆内の対を並べた道で片端と偶数番の割当てがある場合](MarkedPath.md)には、差の大きさに上限を要しない。
- **[最小頂点被覆数と最大マッチング数の差が一つでも半分を保証](OneGap.md)**。両端を除くと差が消える一辺について、両端から目標に接続する二本の辺を使う。さらに差が二で[被覆側の二対が一辺でつながる場合](AdjacentGaps.md)にも半分を保証した。さらに[二対が橋だけでつながり、道の内点が全て次数二なら](BridgeGaps.md)、内点が何個あっても半分が残る。[共通隣点を四点削除後の最小被覆に含められる場合](CommonCover.md)は、分岐や弦を許せる。[共通隣点が必須の場合](CommonTarget.md)も解けた。[二対の距離が三以下](ThreeGaps.md)なら中央の辺をマッチングに使えなくても半分を保てる。[マッチングの相手が道の外で、内点が二つ続けてマッチしている場合](Transverse.md)は距離を制限しない。[未被覆点が交互に現れても](Alternate.md)同じ結論を得た。[内点間にもマッチング辺を許す場合](InternalGaps.md)は距離六まで、さらに最短路上で内部のマッチング辺数と被覆点数を順に最大にして未被覆点が残るなら任意の距離でよい。
- **[全ての連結 König–Egerváry グラフで半分下界](KonigHalf.md)**（二点以上）。独立数と最大マッチングの本数の和が頂点数になる場合全てを含む。二つの最大独立集合の共通部分を最小にし、途中で確保できた組に応じて目標を交換する。
- **[最大独立集合に二つずつ隣点を持つ盤での半分下界](TwoNeighbours.md)** では、補集合を覆うマッチングがあれば、奇閉路があっても同じ目標への二手順で足りる。
- **[指定穴でも独立数の半分を切り捨てまで残す](AssignedHole.md)**（二点以上の連結二部）。初期穴からの道で目標を切り替え、木の外の辺があるときには木を取り直す。四角形での処理も含めて有限条件を検査した。
- **[全ての連結二部グラフで半分下界](Half.md)**（二点以上）。二つの最大独立集合を狙う手証明と C++20 の帰納の検査であり、得点から実際の終局を得る部分には [Lean の証明](AssignedScore.md)もある。
- 原問では[全連結盤の下界](General.md)に使う応答と費用評価を [Incident](EdgeLoss/Incident.lean) で検証した。[初期穴を指定した下界](Complement.md)では準備後の手順と費用を [Complement](EdgeLoss/Complement.lean) で扱う。森を使う準備と[二部での線形の改善](Linear.md)、続く[全ての連結二部グラフで $4F\ge\alpha+1$ を示す証明](Thirds.md)は手証明である。[実際の跳躍を再生する検査](ReplayBip.md)で二つの二部手順を照合した。[二つの部の得点の和](Paired.md)を使うと $3F\ge\alpha+1$ が成り立ち、完全マッチングがあれば半分に届く。手証明と [有限表の検査](check_paired.cpp)を使い、[別実装](audit_paired.py)で代表木の跳躍列を再生した。[初期穴をどこに置いても得られる下界](FixedPair.md)と、[子の個数を問わない帰納と得点の形式化](EdgeLoss/PairClosure.lean)もある。[途中の得点の強化](Deficiency.md)では、相手側の全点でも組にできない駒を利用した。[5 対 1 の重み付きの評価](Weighted.md)で片方の部が最大独立集合なら半分に届く。[その部に穴を指定した場合](WeightedFixed.md)も部の差が二以上なら同じ。[奇閉路に当たる点を除く拡張](MatchedGain.md)では、途中の得点を元の盤での終局に引き継ぐ部分を [Lean](EdgeLoss/MatchedGain.lean) で示した。

## 典型的な形

[Shape](EdgeLoss/Shape.lean) の `shape` が原稿の定理2。`ED` に数えた同型類のうち、十分大きい n で例外の割合は $2^{-n}$ 以下となる。残りの各同型類の**全ての代表、連結性を保ち一駒でも損失を生む全ての辺**について、次が成り立つ。k 駒以上を失う辺とは別の辺でもよい。

元の盤で次数が ⌊n/100⌋ を超える点を中心とする。辺を消した盤で中心から最も遠い点を選び、そこから中心までの最短路を一本取れる。[PathShape](EdgeLoss/ShapePath.lean) には、その道と次の三つの評価が入っている。B は k だけで決められる。

- 道の長さと $\log_\varphi n$ の差の絶対値は B 以下。
- 中心の外にあって道に入らない点は B 個以下。
- 道の内点のうち、**削除前**の次数が 2 と異なる点は $3B+3$ 個以下。

さらに `shape_rate` では任意の $c>0$ を先に指定し、B を k と c に応じて取り直せば例外の割合を $2^{-cn}$ 以下にできる。これは [ED の下界](EdgeLoss/Main.lean) と [外側を持つ盤の上界](EdgeLoss/Probability.lean) の指数の差から出る。c によらず同じ B が使えるとは主張していない。

## 続編で分かったこと

[大きな損失はどれだけ珍しいか](Next.md)を、損失が一度でも起きる非同型盤の中で調べた。同じ盤ではどの辺を消すか選べる。連結性を保つ削除だけを数える。

- [LossTail](EdgeLoss/LossTail.lean) の `conditional_reserve` で、35 駒以上を失える割合は十分大きな n で $2^{-n/2}$ 以下。最大損失を $M_n$ としたとき、[FullTail](EdgeLoss/FullTail.lean) の `reserve_tail` は、全ての $35\le k\le M_n$ について同時に $2^{-(9k+39)n}\le\mathrm{ED}_k(n)/\mathrm{ED}_1(n)\le2^{-kn/10^{18}}$ を示す。`tenth_tail` は $k=\lfloor n/10\rfloor$ でこの割合の逆数の二進対数が n の二乗の規模になることを確認する。
- [Uniform](EdgeLoss/Uniform.lean) と [Phase](EdgeLoss/Phase.lean) は、黄金比の対数からのずれを評価する。道の長さを切り上げる境目は、実際の頻度の剰余の振動を示すには足りない。[Parry](EdgeLoss/Parry.lean) の跳び返しで遠方の駒を処理すると、大きな k にも進める。
- [CliqueLoss](EdgeLoss/CliqueLoss.lean) は $M_n\ge\lfloor\max(n-19,0)/9\rfloor$ を全ての n で保証する。[Tight](EdgeLoss/Tight.lean) は片側 $3p$ 本の枝と十分長い道を持つ特定の盤で、指定した一辺の損失が正確に $2p-1$ であることを示す。係数 $1/9$ の[先行する手証明](../../research-round-13/edge-deletion-exact.md)は道を付けない別の盤を使う。

[原典と近接する結果](PriorSolitaire.md)では線グラフや到達の整数計画を含めて既報と照合した。[取り出しの順序と最小費用](Army.md)は同じ駒数の要求をまとめる場合と順次取り出す場合を結び付ける。[切断点を使う計算法](Service.md)は、木の一点に送れる最大数と、複数点への取り出しの最小費用を扱う。終局の完全一致にはこの判定を使えない。

[先端まで駒を届ける問題](Delivery.md)では、任意の配置から始め、途中で先端を占有すれば成功とする。辺削除の頻度とは初期配置も成功条件も異なる。

- 補給点の全てが入口につながる場合、[Cone](EdgeLoss/Cone.lean) がフィボナッチ数とマッチング数による必要十分条件を与える。[Pagoda](EdgeLoss/Pagoda.lean) と [Minimal](EdgeLoss/Minimal.lean) は、単調な非負の頂点重みを全て使っても届くかどうか判定できない例と、その型での最小性を示す。
- 補給点同士が完全グラフの場合、[TwoWeights](EdgeLoss/TwoWeights.lean) が二つの整数での判定を与える。[RandomSupply](EdgeLoss/RandomSupply.lean) で典型的な標識付きの補給グラフを扱い、[DensityRadius](EdgeLoss/DensityRadius.lean) では到達可能な最大長の補正値と接続密度 $1/\varphi$ の境目を調べた。ここでは同型を除かない。
- 独立の有限検査は `python3.12 -B check_delivery.py`。条件と期待する出力は[追試の節](Delivery.md)を参照。Lean の証明はこの計算に依存しない。

## 証明をたどる

- [Game](EdgeLoss/Game.lean) は初期穴、合法手、終局、最大残存数、連結性を保つ辺削除、非同型数を定義する。[Terminal](EdgeLoss/Terminal.lean) が終局の独立性と、損失があれば削除後の値が独立数未満になることを示す。
- [Cost](EdgeLoss/Cost.lean) は再帰の費用を黄金比のべきで抑え、予算を超えたときの深い点の個数を評価する。[Path](EdgeLoss/Path.lean) は逆向きに黄金比の負べきを使う。枝ごとに穴の個数を持つ圧縮表現で、重みの単調性と損失を示す。[Branch](EdgeLoss/Branch.lean) は[第21巡の Lean 4.36 用ソース](../../research-round-21/solitaire/Branch.lean)の局所不等式を 4.37 のモジュールとして取り込んだ。
- [Counting](EdgeLoss/Counting.lean) は同型類の数を上下から挟む。上界では、固定した頂点への近傍で残る頂点を整列する。近傍の多重集合を数えることで、原稿の Burnside による漸近同値を使わずに主項に必要な精度を確保する。[Entropy](EdgeLoss/Entropy.lean) と [Probability](EdgeLoss/Probability.lean) は疎な外部を持つ盤の数を評価する。空のカットを持つ例外も含む。
- [Gadget](EdgeLoss/Gadget.lean) は道と二組の枝の付いた盤を定義する。[Before](EdgeLoss/Before.lean) で削除前の手順を実行し、[After](EdgeLoss/After.lean) で削除後の全合法手を重みの計算に結び付ける。[Construction](EdgeLoss/Construction.lean) はこの差から、独立数を実現する連結な盤を遠端に付けると指定の損失が生じることを導く。`bridge` は削除する辺の変数名であり、グラフ論でいう橋ではない。
- [Clearance](EdgeLoss/Clearance.lean) の `reach_maximal` は密な中心、集合間の辺、外側の費用の条件から、指定した極大独立集合を終局として実現する。[Prepare](EdgeLoss/Prepare.lean) で中心の穴を先に用意し、[Play](EdgeLoss/Play.lean) で深い頂点から順に空ける。[Hamiltonian](EdgeLoss/Hamiltonian.lean) では最長閉路を延ばす議論から必要な閉路を作り、[Endgame](EdgeLoss/Endgame.lean) で駒を一つにする。最後に駒と穴を交換して逆順にたどる。
- [Dense](EdgeLoss/Dense.lean) の `loss_thin` は、損失があれば辺のないカットか疎な外部があることを示す。原稿とは定数や途中の仮定が異なる。特に集合間の辺を保証するため、互いに素な各 ⌊n/50000⌋ 点間に辺がない盤を先に例外に入れて数えている。

## 検証の範囲

原稿の定理1・2の結論を、途中の補題や定数に変更を加えて独立に形式化した。非連結の場合を扱う第6節、続編の振動と個数の精密評価の全体はこの形式化の対象外である。問題13の原問は[外部の Lean 証明](../solitaire-half-audit/README.md)により二頂点以上で解決済み。[葉を指定した半分下界](../../research-round-29/paired/Leaf.md)も別ビルドで証明した。AI による形式化であり、人による専門査読と新規性の確認は残っている。
