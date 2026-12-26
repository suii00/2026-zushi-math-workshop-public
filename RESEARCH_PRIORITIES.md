# 次の研究で何を確かめるか

2026年12月26日。[全体評価](RESEARCH_REVIEW.md)に基づく優先順。最初に取り組むのは13。続く二件は異なる方向に研究を進める場合の候補とする。

## 1　問題13　指数の極限を決める一成分と半分予想

第22巡で[二駒の指数 6](lean/edge-loss/Save6.md)、[三駒の指数 11](lean/edge-loss/Seventeen.md)、[固定した幅の振動式](lean/edge-loss/AllExponent.md)が得られた。次の問いを優先する。

1. [同時に増やす場合の係数](lean/edge-loss/Joint.md)が 5 となるための[一成分の条件](lean/edge-loss/Slope.md) $5d(A,x)\le|A|$ を任意の連結グラフで調べる。[通常の対の数に比例した余裕](lean/edge-loss/Margin.md)から $3+1/4482\le\gamma\le5$ を得た。次は、通常の対が少ないときにも余裕を得る方法を調べる。[単閉路](lean/edge-loss/UnicyclicSharp.md)、[閉路階数 2](lean/edge-loss/Theta.md)、[閉路階数 3](lean/edge-loss/Tricyclic.md)まで、また[十五点以下](lean/edge-loss/FifteenAll.md)では上界を確認した。[一点を除けばサボテンの森になる場合](lean/edge-loss/CactusApex.md)では[根までの道が橋だけなら](lean/edge-loss/CactusStems.md)上界が成り立つ。[追加点のどの隣点でもよい](lean/edge-loss/CactusCross.md)ところまでは示した。[追加点から根の側へ一本の橋で入る場合](lean/edge-loss/CactusGraft.md)はその先の閉路を任意にできる。[追加点を避ける最大独立集合がある場合](lean/edge-loss/CactusOptional.md)は全ての根で解決した。[追加点を除いて二成分以上になる場合](lean/edge-loss/CactusDetached.md)も解決した。[一点を除くと森になる場合](lean/edge-loss/CactusWood.md)も全ての根で解決した。根から接点への途中に閉路があっても[互いに隣接せず次数二以上で閉路外の接点が五つある場合](lean/edge-loss/CactusLinked.md)は扱える。[接点自身が閉路上にある場合](lean/edge-loss/CactusWideMarks.md)も射影の間に広い弧があれば扱える。七内点で保留された二つの配置と、短い閉路に接点が集まる場合を調べる。[閉路階数 4 の二連結盤全体](lean/edge-loss/RankFourStretch.md)で $5d\le n-1$、$d\le10$ を示した。次は付属木を一つ持つ盤で、根が核の側にある場合と木の中にある場合に分け、[手順の延長に使う辺](lean/edge-loss/Stretch.md)を確保できるか調べる。非自明なブロックが複数でも[階数 4 で葉のない連結盤](lean/edge-loss/RankFourLeafless.md)は全て解決した。[葉が一枚のときは反例があっても全体で 64 点、2-コアの外で 15 点まで](lean/edge-loss/RankFourLeaves.md)と分かった。道を付ける点の旧手順後の占有と独立数への寄与を追い、根を葉に指定する場合と避ける場合の違いを調べる。さらに、[等号を保つ追加辺](lean/edge-loss/SquareEquality.md)の範囲を越えて終点の修正を扱う。[木に限った係数](lean/edge-loss/TreeOptimal.md)は $31/6$ と決まった。[サボテンでの鋭い上界](lean/edge-loss/CactusRank.md) $31d\le6n+2\beta-1$ を、閉路が辺を共有する場合にも調べる。[二本の枝での指数上界 $5k-1$](lean/edge-loss/EvenFans.md)をさらに改善できるか、[サボテンで得た定数誤差](lean/edge-loss/CactusPrice.md)が一般の頭部でも得られるかを調べる。
2. 最小頂点被覆数と最大マッチング数の差が[零](lean/edge-loss/KonigHalf.md)か[一](lean/edge-loss/OneGap.md)なら半分を残せる。差が二でも[被覆側の二対が辺でつながる場合](lean/edge-loss/AdjacentGaps.md)は解決した。[橋だけの道で内点が次数二の場合](lean/edge-loss/BridgeGaps.md)と[二対に共通の隣点がある場合](lean/edge-loss/CommonTarget.md)にも進んだ。[距離三](lean/edge-loss/ThreeGaps.md)でも半分を示した。[マッチングの相手が道の外にある場合](lean/edge-loss/Transverse.md)は、被覆される内点が二つ連続すれば道の長さを制限しない。[交互の場合](lean/edge-loss/Alternate.md)にも延びた。[最短路上で内部のマッチング辺を最大にする](lean/edge-loss/InternalGaps.md)と二対の距離が六以下なら半分を残せる。さらに道上の被覆点を最大にして未被覆点が残る場合も距離を問わない。さらに[反例ならどこで切っても両側の手順がつながらないこと](lean/edge-loss/AllTwoGaps.md)を四段階の帰納に使い、差が二の全例で半分下界を得た。差三でも[六点が連結](lean/edge-loss/ConnectedPairs.md)か[三対に共通の隣点がある](lean/edge-loss/ThreePairHub.md)場合には半分を保証した。二対が隣り合い、もう一対がそこから距離二のときは[七点の道で三つの指定を取れる場合](lean/edge-loss/SevenPath.md)まで進んだ。次は接続が分岐する場合と、道で指定を一つ外す場合を調べる。[対を並べた道の定理](lean/edge-loss/MarkedPath.md)では片端に必要な追加の目標を省けるかを調べる。
3. [黄金比と分布の英語稿二本](research-round-25/solitaire/README.md)は[偶数長の訂正](lean/edge-loss/ForcedPair.md)を反映して組版した。次は[二形の外の相対個数](lean/edge-loss/ThirdRelative.md)で閾値が対数の二乗程度でも誤差を抑えられるかを調べる。とくに入口の一つ前に接する項の大きさと、二項分布の累積確率を近似する誤差を分けて検討する。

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

[全ての山が正の二つの断面](research-round-21/simplicial/README.md)で、周期を支配するものを調べる。固定四山の和から対角線の有限性は分かるが、得られる状態数上界は粗い。まず $(1,b,1,u,1,v)$ で、差1の断面を更新するのに他の差のどの情報が不可欠かを調べる。周期の予想は遷移の閉包か無限反例族で判定する。数個の $b$ に一致するだけの式は保留する。

## 優先順を変える条件

- [09の概素数円](review/numbers.md)は、篩の専門家が式(2)〜(4)の一様性を独立に確認できれば、発表候補を再選定する。外部定理の適用条件を一つずつ比較できる形にしておく。
- [10の回帰条件](output/open-math-os/problem10/README.md)は、全軌道で長い商の反復を強制する仕組みが出たら優先する。長い一軌道の記録更新だけでは判断を変えない。
- [08](review/words.md)と[15](review/geometry.md)では、外部の解決報告をまず検証する。重複を避け、短い符号や少数の平行線に対する鋭い境界を独立の問題として扱う。16では長さと面積の両方の検査を通る非凸な候補に絞る。
- 既存の主要結果に反例や直接の先行例が出たら、[品質基準](QUALITY.md)に従い、評価と要約の訂正を最優先にする。
