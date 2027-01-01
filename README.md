# ずしフェス数学 Workshop の16問を追う

2026年11月14日に ZEN大学逗子キャンパスで開かれた「ずしフェス数学 Workshop」の問題を、イベント後も個人で調べた研究ノートです。組合せゲーム、文字列、整数列、グラフ、幾何の問題について、証明の草稿、計算に使ったコードとデータ、Lean 4 の形式証明を収録しています。

[主催者の問題一覧](https://zushi-math-workshop.hora-algebra.chatgpt.site/#problems) · [公開論文と参加者の報告](https://zushi-math-workshop.hora-algebra.chatgpt.site/outcomes/) · [研究の始め方](https://zushi-math-workshop.hora-algebra.chatgpt.site/start/)

[**厳選した3件と具体例**](RESULTS.md) · [第36巡の結果と検算](research-round-36/README.md) · [第35巡の結果と検算](research-round-35/README.md) · [第34巡の結果](research-round-34/README.md) · [第33巡の結果](research-round-33/README.md) · [評価](research-round-33/Review.md) · [追試](research-round-33/Verify.md) · [第32巡の結果](research-round-32/README.md) · [評価](research-round-32/Review.md) · [追試](research-round-32/Verify.md) · [第31巡の結果](research-round-31/README.md) · [評価](research-round-31/Review.md) · [追試](research-round-31/Verify.md) · [第30巡の結果と検算](research-round-30/README.md) · [第29巡の評価](research-round-29/Review.md) · [結果と検算](research-round-29/README.md) · [第28巡の評価](research-round-28/Review.md) · [同巡の検算](research-round-28/README.md) · [第27巡の結果と独立検算](research-round-27/README.md) · [全16問の再評価](RESEARCH_REVIEW.md) · [全16問の一覧](#問題一覧) · [手元での検算](#手元で検算する) · [引用方法](#出典とライセンス)

## 読み始めるには

- **一つだけ読むなら**　[辺を一本消すと、なぜ黄金比が現れるのか](research-round-21/solitaire/README.md)。四角形の例から出発して、ゲームで例外が起きる頻度と、例外に共通する形を結び付けます。[日本語PDF（全10ページ）](output/pdf/edge-loss-ja.pdf)と[英語原稿](output/pdf/edge-loss.pdf)に証明と図があります。[日本語HTML](output/html/edge-loss-ja.html)をダウンロードしてブラウザで開くと、一手ずつ盤面を見比べられます。[定理1・2の Lean 証明と追試](lean/edge-loss/README.md)もあります。
- **問題13の原問は二頂点以上で解決**　二頂点以上の連結盤では初期穴を一つ選んで、独立数の半分以上の駒を残せます。[@avigshragai の公開 Lean 証明を再ビルドし、駒を動かす規則と照合](lean/solitaire-half-audit/README.md)しました。一頂点は反例です。[辺削除の上界との関係](lean/solitaire-gain/literature/recheck/report.md)も調べました。
- **使う手が決まっているとき**　各点に置ける個数に上限があっても、一手で一個だけを消費する操作には[全ての手を実行できる必要十分条件](research-round-31/exchange/Entries.md)があります。穴を数えると、ソリティアの跳躍もこの形です。[途中で余分な一枠を置ける場所と最小費用](research-round-31/exchange/Shared.md)も決まります。
- **長い手順をどう短く書けるか**　正の循環を持つ[重み付きマークグラフ](research-round-33/counts/General.md)で、目標に到達できるときに最短の手順を、同じ部分を何度も使える直線文法で表します。さらに任意の有限語について、[長さごとに部分語の種類数を制限すると、最悪で何規則が必要か](research-round-33/counts/Delta.md)を調べました。[文字の種類数も固定した場合](research-round-33/counts/Alphabet.md)を含みます。[通常文法の論文草稿](research-round-34/grammar/Paper.md)に加え、[結合する二語の長さの比を二以下にする変換](research-round-34/grammar/Grid.md)と[長さの差を抑えた場合の最悪規則数](research-round-34/grammar/Difference.md)をまとめました。差の制約についても、指数が固定有理数のとき[整数文字から線形時間で構成](research-round-34/grammar/Linear.md)できます。[使う文字数を決めたとき、長さ二の上限を一つ増やすと最悪規則数がどう変わるか](research-round-35/grammar/Exact.md)も調べました。 さらに、[短い部分語の種類数に上限を課す長さを変えると、最悪の規則数がいつ減り始めるか](research-round-36/grammar/Rising.md)を決めました。
- **一個を二個に、二個を一個に移すとき**　一か所から一か所へ移すこの二種類だけでも、[指定点に一個置けるかの判定は PSPACE 完全です](research-round-32/counts/Dyadic.md)。途中の個数に上限は設けません。量化ブール式の二つの分岐を、同じグラフの両側から検査します。
- **枝を一つの中心に集めるとき**　[各枝が三手以下なら五つの共通価格](research-round-31/arms/FivePrices.md)から全体の最少価格が求まります。四手からは全価格を調べても切り上げだけでは足りません。[誤差の最大値](research-round-31/arms/Gap.md)と[順序を含む厳密な合成](research-round-31/arms/Quota.md)を求めました。
- **六山から安定結婚へ**　[一つの層で強制される周期](research-round-31/nim/Rotation.md)から、[周期的な希望順を持つ任意次元の格子での解の増え方](research-round-31/nim/Frozen.md)を調べました。六山の固定差ごとの高さの有界性は未解決です。
- **半分を下回る初期穴**　二頂点以上の連結盤では、初期穴を指定して半分に届かないのは[隣点が葉一枚か二枚と非葉一点である場合](research-round-29/half/LowSupport.md)に限られます。最小次数が二以上なら、どの穴からでも半分を残せます。[木で初期穴を選べば、独立数の三分の二以上を残せます](research-round-29/dual/FreeTrees.md)。
- **このリポジトリでの別証明**　[最小頂点被覆数と最大マッチング数の差が二以下なら半分を残せます](lean/edge-loss/AllTwoGaps.md)（二頂点以上の連結盤）。差が三でも、[被覆の分解で得た三対の六端点が、あと四点以内でつながれば半分を残せます](lean/edge-loss/FourConnectors.md)。さらに[追加点数を最小にする選び方の一つで二対が隣り合えば](lean/edge-loss/PivotArmSweep.md)、追加点が何個でも半分を残せます。[ある一対から残り二対への距離がどちらも三以下](lean/edge-loss/CrossingArms.md)なら十分で、直径三以下の盤もここに含まれます。[共通の一点から各対までの距離が二以下の場合](lean/edge-loss/RadiusTwo.md)も解け、半径二以下の全てを含みます。[三対をつなぐ追加点数を最小にすると追加点どうしをマッチできない場合](lean/edge-loss/StarJoin.md)も証明できました。差を問わず、[ある一点とその隣点の中に各対の少なくとも一端がある場合](lean/edge-loss/InsideCentre.md)も解決しました。
- **対を加えるとき**　[一つの点に二対以上のそれぞれの片端を結べば](lean/edge-loss/PairInsertion.md)、追加点にどんな辺を加えても、元の各初期穴で最大残数が減りません。一対だけでは減る例が無限にあります。
- **遠く離れた対**　[交互路でつながるとき](lean/edge-loss/AlternatingTree.md)や[片端が単体的で、残りが連結なとき](lean/edge-loss/SimplicialPairs.md)には、対の本数と距離に上限を置かずに半分予想の十分条件が得られます。後者は[各対の共通隣点を一つの目標集合から選ぶ条件](lean/edge-loss/TriangleCover.md)に緩められます。
- **星の辺を奇数長の道に替えた木**　[長さがまちまちでも、全て三以上なら最大残数が分かります](lean/edge-loss/OddSpider.md)。一つの腕に一駒余分に残す費用はフィボナッチ数で決まります。長さ五の腕六本なら、中心を穴にすると13駒、穴を選べば14駒残ります。
- **長さ六以上の偶数の道を束ねた木**　[独立数から一駒に加えて腕三本につき一駒を失います](lean/edge-loss/EvenSpider.md)。中心を穴に固定すると、さらに腕の本数を三で割った余りだけ失います。[長さ六以上なら偶奇が混ざる場合の最大残数](lean/edge-loss/MixedSpider.md)も求められます。
- **整数の増加率と任意の周期**　[分岐点が二つの木](lean/edge-loss/TwoStars.md)で、毎回同じ組の道を増やしたとき、最大残数の一次項は整数係数でも残りの最小周期を任意の正整数にできます。[分岐点をさらに増やす](lean/edge-loss/ManyStars.md)と振れ幅もいくらでも大きくできます。
- **最良の初期穴**　[櫛を束ねた木](lean/edge-loss/CombStars.md)の最大残数を求めました。中心を穴にする場合に比べ、自由に選べる効果は、独立数からの不足の計算で長い方から二本を外すことに等しくなります。
- **同じ盤を繰り返すとき**　[中心の一点に同じ盤を何個もつなぐ](lean/edge-loss/RepeatedArms.md)とき、一個あたりに残せる駒数の極限は、局所手順を高々三種類混ぜる線形計画で決まります。どこを初期穴にしても極限は同じです。[この族での独立数からの不足率の極限の上限が $1/\gamma$ です](lean/edge-loss/PriceTransfer.md)。
- **各点に星を付けるとき**　[どの枝とどの枝を組にできるかを最大流で調べると](lean/edge-loss/StarMatching.md)、葉数や枝数の上限を置かずに、全ての初期穴での最適値が元の盤の点数以内の誤差で分かります。
- **複数の接続先があるとき**　[コピー同士を結ぶ辺も許す場合](lean/edge-loss/ReplicaFlow.md)にも、配置ごとのコピー数と各点での収支から、残せる駒数と指定根の手数を一定の誤差で求められます。[各個数を等差数列に沿って増やすと、一次部分を引いた誤差は最終的に同じ列を繰り返します](lean/edge-loss/ReplicaPeriod.md)。
- **指定根の位置**　[いくつかの種類の腕を一点に集める](lean/edge-loss/ExteriorPrice.md)と、根操作を許す手数の一次部分について、外側の盤からは指定根までの距離と、最短路の最初の辺が三角形に入るかどうかだけ分かれば十分です。
- **損失の頻度**　[二本腕から外れる形](lean/edge-loss/SecondShape.md)も、そのほとんどが三本腕になると分かりました。[二つの形に戻る盤](lean/edge-loss/MixedShape.md)や、[どちらにも入らない盤](lean/edge-loss/ThirdRelative.md)の数も求めました。[英語稿（全12ページ）](output/pdf/oscillation.pdf)で黄金比の次の項が振動する理由を示します。[図の作り方と独立検算](research-round-25/solitaire/README.md)も用意しました。
- **損失の大きさ**　[一駒](lean/edge-loss/Oscillation.md)と比べて、[二駒以上](lean/edge-loss/Save6.md)は $2^{-6n+o(n)}$ 倍、[三駒以上](lean/edge-loss/Seventeen.md)は $2^{-11n+o(n)}$ 倍です。[任意の固定した損失幅どうしの比](lean/edge-loss/AllExponent.md)についても、指数が収束するかを有限計算で判定できます。[端部を指定すると振動が残る例](lean/edge-loss/Lag.md)、[個数を近似する有限和](lean/edge-loss/AllRelative.md)、[不足のある盤との個数比](lean/edge-loss/AllK.md)、[もう一駒失うごとの減り方](lean/edge-loss/Spacing.md)も調べました。
- **一駒当たりの指数**　[極限](lean/edge-loss/Slope.md)を $\gamma$ とすると、[$4\le\gamma\le5$](research-round-35/cover/All.md) です。[頭部を木に限った場合の極限は $31/6$](lean/edge-loss/TreeOptimal.md) です。第35巡では、二点以上の全ての連結盤と根で $4d+1\le n$ を示しました。第36巡で[下界の証明を再点検](research-round-36/cover/Audit.md)し、[二十八点以下の全ての連結盤と指定根](research-round-36/counter/Trimmed.md)で五倍評価を確認しました。[最大マッチング数 $\nu$ が十二以下なら $2d\le\nu$](research-round-36/cover/Twelve.md) です。一般の $\gamma=5$ は未解決です。[どの連結盤でも根を一つ選んで手数の超過を点数の五分の一以下にできること](research-round-29/spectrum/Separate.md)と同値です。
- **途中の配置から残せる駒数**　[空いた点が二つ](research-round-32/verification/Occupied.md)でも[それより多くても](research-round-32/counts/OccupiedMany.md)、今ある駒から互いに隣り合わないように選べる最大個数の半分以上を、通常の跳躍だけで終局に残せます。空いた点が一つだけのときには成り立たない五点の例があります。[穴数とこの最大個数をどちらも指定しても](research-round-32/counter/Sharp.md)、半分を切り上げた保証値は最大次数三以下の木で最良です。
- **根を指定した手数の等号**　二点以上の連結盤で、根を指定した最少有料手数 $m$ と独立数 $\alpha$ から $d=m+\alpha-n$ とすると $2d+1\le\alpha$ です。[等号は二点の盤と、四角形に葉を一枚付けてその葉を根にした盤だけです](research-round-29/half/TwinEnd.md)。[根に木を付けたときの $n-5d$ の最小値は七候補で決まります](research-round-29/rank/MinimalTrees.md)。
- **被覆数でどこまで手数が決まるか**　最小頂点被覆数 $\tau$ を固定すると、[二点以上の全ての連結盤と根での $d$ の最大値は $\lfloor\tau/2\rfloor$](research-round-35/root/Four.md) です。木で達成でき、$2d=\tau$ には[根が葉で、最大独立集合が一つだけであることが必要](research-round-35/cover/Forced.md)です。さらに[七点以上で $4d+3\le n$](research-round-35/root/Three.md) が成り立ち、十一点と十五点で等号になります。[十六点以上で等号なら三十一点以上が必要](research-round-36/root/Odd.md)で、[マッチング数が被覆数と等しければ根は全ての最大独立集合に属する葉](research-round-36/root/Mandatory.md)です。[根を除いて穴の動きを追う別の方法](research-round-32/counts/Project.md)では、跳躍の回数を決めた後に残る難しさが分かります。別の費用で、[終点の候補を個別に選んだ最小値と、同時に独立に選ぶ最小値の差](research-round-33/counts/Gap.md)も決まりました。
- **五倍評価を満たす盤**　木に白黒の二色を付け、白は独立で、どの黒点も白い隣点を二つ以上持つとします。[黒点どうしに自由に辺を加え、木で白い隣点が三つ以上ある黒点からは白点にも自由に辺を加えられます](research-round-35/counter/HighBranches.md)。どの根でも $5d\le n-1$ です。さらに、木で白い隣点が二つの黒点一つにも白黒辺を加える場合に、[距離や点数を問わず $5d\le n$](research-round-36/matching/Exception.md) を示しました。[黒が十七点以下ならその点も空にできます](research-round-36/matching/Windows.md)。
- **一つの点の隣点だけで全ての辺を覆えるとき**　それが最小の頂点被覆なら、[どの根でも $9d\le n+4$](research-round-36/root/Constant.md) です。係数九は[各枝に葉を二枚ずつ付けた木](research-round-36/root/Hub.md)で、定数四は四角形に葉を一枚付けた盤で決まります。
- **辺を一本加える場所**　白黒交互の八点の閉路で、黒点に白い葉を一枚付けます。一穴から通常跳躍だけを使うと、[向かい合う黒を結べば最大四駒、二辺離れた黒を結べば五駒](research-round-35/counter/OneEdge.md) です。どの穴から目標を達成できるかも決まります。
- **閉路で全点を覆えるとき**　互いに頂点を共有しない閉路で全点を覆え、独立数が点数の半分なら、[どの根でも $5d\le n-3$](research-round-30/LongCycles.md) となります。四角形がいくつあっても成り立つ計算機援用証明です。[偶閉路の外に一点だけ残り、独立数が $(n+1)/2$ の場合も $5d\le n$](research-round-30/Hub.md) です。[閉路どうしを一点ずつ介して木の形につなぐ場合](research-round-30/Connectors.md)も、長さ16以上の各閉路で接続位置を三か所までに限れば、どの根でも $5d\le n-4$ です。一般の $\gamma=5$ は未解決です。
- **五分の一の上界**　[全ての単閉路成分での五分の一上界](lean/edge-loss/UnicyclicAll.md)と[等号分類](lean/edge-loss/UnicyclicSharp.md)、[閉路階数二の θ 型](lean/edge-loss/Theta.md)と[閉路階数三以下の全ての成分での上界](lean/edge-loss/Tricyclic.md)があります。[根の除去後の閉路階数が二以下なら葉数を問いません](lean/edge-loss/BranchApex.md)。階数四では[二連結な盤の十七種類の核](lean/edge-loss/RankFourKernels.md)から[葉のない全連結盤での厳密な不等式](lean/edge-loss/RankFourLeafless.md)に進みました。[葉が一枚](lean/edge-loss/LeafCore.md)でも[二枚](lean/edge-loss/TwinCore.md)でも、任意の根で五分の一以下です。[指定根が 2-コア上にあれば](lean/edge-loss/RankFourInside.md)、付け根の数や位置も、木の形も問いません。さらに[根の位置の制限を外し、階数四までを解決しました](lean/edge-loss/RankFourAll.md)。[階数五で根が 2-コア上にある場合](lean/edge-loss/RankFiveCore.md)に加え、コアから[距離一の全ての根](research-round-29/rank/BridgeSide.md)、[距離二の葉](research-round-29/rank/Leaves.md)、[距離35以上の全ての根](research-round-29/rank/Distance.md)も解決しました。
- **閉路の数を限らない場合**　[閉路が辺を共有しない全ての成分での上界](lean/edge-loss/CactusAll.md)と[閉路数に応じた係数](lean/edge-loss/CactusRank.md)、[独立数を変えずに一点を除いてサボテンの森になる場合の上界](lean/edge-loss/CactusOptional.md)、[一点を除くと森になる全盤での上界](lean/edge-loss/CactusWood.md)、[二点間の道の本数によらない上界](lean/edge-loss/ParallelPaths.md)があります。
- **指定した独立集合の外に残す駒**　[複数の中継点と交互偶閉路](research-round-31/cycles/Branches.md)では長さ34以下なら接続位置を問いません。長い閉路では[唯一の最大独立集合の内側だけを使うと五分の一を超える例](research-round-31/cycles/Ring.md)があります。[サボテンでの $5d=n$ の全等号例](research-round-31/extreme/Critical.md)も分類しました。
- **サボテンの最大値**　[点数と閉路数の上限を指定した最大超過](lean/edge-loss/CactusParity.md)と[閉路数をちょうど指定した場合の最大超過](lean/edge-loss/CactusExact.md)、[その指数の誤差が有界になること](lean/edge-loss/CactusPrice.md)を示しました。
- **損失幅を増やすとき**　[頂点数と損失幅を同時に増やした場合の定理](lean/edge-loss/Joint.md)、[枝を束ねる構成](lean/edge-loss/FansFull.md)、[一駒当たり五点に近付く四角形の構成](lean/edge-loss/SquareFan.md)、[六駒以上の損失でこれを上回る二本の枝](lean/edge-loss/BinaryFans.md)もあります。
- **増える向き**　[一辺を消して増える最大駒数](lean/edge-loss/Reverse.md)は、3〜8点では一駒、9点以上では二駒です。[二駒の上界と9点で四駒から六駒になる例](lean/solitaire-gain/README.md)を Lean で確認しました。[英語の短報（図入り・2ページ）](output/pdf/solitaire-gain.pdf)では9点以上の例を手で追えます。[日本語の教材](output/html/solitaire-gain-ja.html)で駒を動かして証明をたどれます。[関連論文と公開データの調査](lean/solitaire-gain/literature/report.md)では、同じ例の先行データと、全ての点数に通じる証明を区別しました。[単閉路グラフでは閉路長3と5以上の全てで二駒増える例があります](lean/solitaire-gain/OddCycleGain.md)。[四角形が唯一の閉路なら増加は高々一駒と Lean でも確認しました](lean/solitaire-gain/SharedSquare.md#5四角形の上界の形式化)。[四角形と六角形が一辺を共有すると二駒増える例があります](lean/solitaire-gain/SharedSquare.md)。[四角形での最小例は15点で全13種類です](lean/solitaire-gain/SquareMinimum.md)。15点以上で[閉路階数を点数の二次まで一つずつ指定できます](lean/solitaire-gain/DenseSquare.md)。[終局の穴数を固定して例を数えると、六・七・八穴ではそれぞれ点数の8乗・16乗・24乗の速さで増えます](lean/solitaire-gain/TwinGrowth.md)。
- **損失辺は何本あるか**　[二つ目の振動](lean/edge-loss/SecondWave.md)は、偶数長で黄金比による振動の位置をそろえても残る場合があります。[奇数長](lean/edge-loss/OddWave.md)では位相により四つの場合に分かれます。[英語稿（全16ページ）](output/pdf/loss-counts.pdf)と[数表・反例の追試](research-round-25/solitaire/README.md)を用意しました。[本数分布の近似式](lean/edge-loss/AllPhases.md)、[二本になる確率と分散の訂正](lean/edge-loss/ForcedPair.md)、[二駒以上失う辺が二本以上ある盤の個数](lean/edge-loss/PairCases.md)、[本数と損失を指定した構成](lean/edge-loss/Inserted2.md)があります。
- **二駒損失の形**　[二種類の形](lean/edge-loss/Rigidity2.md)の[個数](lean/edge-loss/Shortcuts2.md)と[交替する整数](lean/edge-loss/Switch2.md)、[形から外れる盤の個数](lean/edge-loss/RareShape.md)、[頂点数が一つ違う盤の個数比](lean/edge-loss/Consecutive2.md)、[二駒損失の割合が頂点を一つ増すごとに下がること](lean/edge-loss/Drop.md)を調べました。
- **初期穴を指定したとき**　[二頂点以上の全連結盤で、どの初期穴からでも $3F_h\ge\alpha$](lean/edge-loss/PairThird.md)を示しました。[英語原稿（13ページ）](output/pdf/fixed-hole.pdf)に図と手で追える完全な証明があります。[初期穴を一辺ずらしたときの最大残数の差](lean/edge-loss/HoleChain.md)は、最大次数三の木でも点数の三分の一に迫ります。
- **半分予想の証明の経緯**　[全連結盤での評価](lean/edge-loss/General.md)と[マッチング数による補正](lean/edge-loss/MatchingGap.md)、[初期穴を指定した下界](lean/edge-loss/Complement.md)と[最大マッチング数を用いる改善](lean/edge-loss/NeighbourLoss.md)、[全ての連結二部グラフで半分に届く証明](lean/edge-loss/Half.md)、[最小頂点被覆数が最大マッチング数に等しい全ての連結盤への拡張](lean/edge-loss/KonigHalf.md)、[被覆数が一つ大きい場合も半分を残す証明](lean/edge-loss/OneGap.md)、[差が二で被覆側の二対が隣接する場合](lean/edge-loss/AdjacentGaps.md)、[二対の間が次数二の点の並ぶ橋の道の場合](lean/edge-loss/BridgeGaps.md)、[二対に共通の隣点がある場合](lean/edge-loss/CommonTarget.md)、[二対の距離が三までの場合](lean/edge-loss/ThreeGaps.md)、[二対をつなぐ道の内点間にマッチング辺がない場合](lean/edge-loss/Alternate.md)、[内点間にもマッチング辺を許して二対の距離が六までの場合](lean/edge-loss/InternalGaps.md)を経て、差が二の全例を扱いました。
- **二部グラフと補給**　[どこから始めても独立数の半分を切り捨てた数は残る二部グラフの証明](lean/edge-loss/AssignedHole.md)、[二部に近い盤への拡張](lean/edge-loss/TargetRepair.md)があります。途中で指定点に届くかを考える問題では、[八駒あっても届かない十二頂点の盤](lean/edge-loss/Delivery.md)を扱います。
- **問題01の円環六山**　[一山とその山に隣り合わない三山の和が等しいときの必敗条件](research-round-27/simplicial/Boundary.md)が分かりました。[一つおきの三山を高さ1に固定](research-round-26/simplicial/README.md)し、残る三山のうち二山の差が[75以下のとき](research-round-27/simplicial/Parity.md)、必敗となる最後の一山の高さを決めました。最小の最終周期は差1で64、[差39〜50](research-round-27/simplicial/Bands.md)で65,536、差72と74で268,435,456です。[差106までと108、110で高さの最小の最終周期](research-round-28/simplicial/Counter.md)、[差112と114での最小の最終周期 $2^{31}$](research-round-28/simplicial/Decode.md)、[差107、109、130での最小の最終周期 $2^{33}$](research-round-28/simplicial/Transient.md)、[差111](research-round-28/simplicial/Wide.md)と[差113での最小の最終周期 $2^{34}$](research-round-28/simplicial/Radius602.md)、[差131まで解の有無の最終周期性](research-round-28/simplicial/Census.md)が分かりました。任意の固定差で、[解の有無が奇数基数の自動列となることと最終周期性が同値](research-round-29/simplicial/Phase.md)です。[差をいくら大きくしても最終周期を持つ等差数列](research-round-27/simplicial/Powers.md)も得られました。

- **第21巡**　[六山を半分にしたときの勝敗の逆転](research-round-21/simplicial/README.md)、[重複のない伝言と良い辺ラベルの最大辺数](review/labeling.md)も独立した原稿にまとめました。[品質基準](QUALITY.md)と[今後の研究課題](RESEARCH_PRIORITIES.md)を併せてご覧ください。
- **以前の証明を読む**　[第17巡の草稿](research-round-17/README.md)に、[Global Fibonacci Nim](output/pdf/fibonacci.pdf)、[素数円](output/pdf/prime-circle.pdf)、[Fool’s Solitaire](output/pdf/solitaire.pdf) の PDF と[二進語の証明ノート](research-round-17/07-abelian/unimodal.md)があります。[Lean で確認した範囲](lean/round17/README.md)も問題ごとに示しています。
- **過去の進展を調べる**　[第20巡の一覧](research-round-20/README.md)では、問題10を除く15問について2026年12月24日時点の結果と残る問いを対にしています。問題10は[周期性の研究ノート](output/open-math-os/problem10/README.md)と[奇素数への帰着](research-round-11/gpf-tribonacci/parity.md)を参照してください。
- **数列を動かしてみる**　問題10の [example.html](output/open-math-os/problem10/example.html) をダウンロードしてブラウザで開くと、初期値 $(149,4549,883)$ から出発し、76回後と288回後に同じ三つ組が現れる様子をたどれます。
- **途中の試行をたどる**　[研究記録](NOTES.md)から各巡の報告、証拠、行き詰まった点に進めます。[初期の記録](RESEARCH_HISTORY.md)には、11月から12月上旬の計算と集中研究の要約を残しています。

## 手元で検算する

> [!CAUTION]
> **セキュリティと利用上の注意**
>
> ここで公開しているプログラムは数学研究と追試のために作成しました。コード作成には生成 AI を利用しており、包括的なセキュリティ監査は行っていません。Lean で数学の定理を検証しても、ビルドや実行の安全性までは保証されません。
>
> 本番環境や機密情報を扱う環境での利用は想定していません。事前に GitHub 上などでコードと依存関係を確認し、必要に応じて仮想マシンなどの隔離環境を使ってください。[実行時の注意と脆弱性の非公開報告先](SECURITY.md)もご覧ください。

リポジトリのルートから実行します。以下の3例は Python 3.12 の標準ライブラリだけで動き、ネットワーク接続や API キーは不要です。`assert` を使う検算があるため、最適化オプション `-O` は外してください。

```sh
python3.12 -B problems/03-global-fibonacci-nim/verify_cancellation.py
python3.12 -B problems/09-sun-prime-circle/verify_circle.py
python3.12 -B research-round-20/geometry/bound14.py
```

| 問題 | 確認する内容 | 実行結果の目印 |
|---|---|---|
| 03 | 等しい二山のサイズが2・3・4のときの勝敗を、再帰計算と照合 | `Independent direct outcome checks: 6350` |
| 09 | 指定した奇素数が各辺の値を割らない円を構成して検算 | `Verified 733 constructed circles.` |
| 14 | 60頂点での辺数の上界計算と174辺の構成を検算 | `upper 175` と `174 edges verified`（[出力全文](research-round-20/geometry/bound14.log)） |

第21巡と続編の[有限検査16件](scripts/check_review.py)は `python3.12 -B scripts/check_review.py` でまとめて実行できます。最後の表示は `16 finite checks passed` です。有限計算が各定理のどの範囲を支えるかは[研究評価](RESEARCH_REVIEW.md)を参照してください。

Lean の版と Mathlib の要否は証明ごとに異なります。[第17巡の再現手順](lean/round17/README.md)では Lean 4.36.0 だけを使います。C++ のコンパイル方法は [問題02・04](sprint-p04-p02/REPRODUCE.md)、[問題13](sprint-p13/REPRODUCE.md)、[問題14](sprint-p14/REPRODUCE.md)と[最小次数3以上の場合](sprint-p14-d3/REPRODUCE.md)を参照してください。過去の巡のデータを読む検算もあるため、ディレクトリ構成は保ってください。

[![検証状況](https://github.com/suii00/2026-zushi-math-workshop-public/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/suii00/2026-zushi-math-workshop-public/actions/workflows/verify.yml)

[GitHub Actions](.github/workflows/verify.yml) では、上の3例、第21巡と続編の有限検査、[枝の重みの Lean 検証](research-round-21/solitaire/Branch.lean)、[問題10の計算例](output/open-math-os/problem10/example.py)、第17巡と問題10の Mathlib を使わない Lean 証明、問題02・04の証書 ZIP、[Markdown の相対リンク](scripts/check_publication.py)を検査します。[辺削除の Lean プロジェクト](lean/edge-loss/README.md)には Mathlib を使う専用ジョブを設け、警告をエラーとするビルド、依存公理の記録との照合、全モジュールの証明の再生を行います。全資料の再現や新規性の確認は対象外です。

## 問題一覧

問題名のリンクは出典サイト、右のリンクはこのリポジトリ内の資料です。各行では、原問のうちどの範囲を調べたか、または関連してどんな問いを扱ったかを示しています。

| 番号 | 原問 | 研究ノートと検証範囲 |
|---|---|---|
| 01 | [Circular Nim (6,2) の必敗局面分類問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/circular-nim/) | [奇数総数は19以上が必要十分](review/games.md)。[全山が正でも半減が勝敗を変える無限族](research-round-21/simplicial/README.md)と[三山部分ゲームの周期96](research-round-1/01-proof/README.md)。 |
| 02 | [Gale’s Nim の4山分類問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/gales-nim/) | [小さい二山を固定した勝敗の分類](research-round-16/gale/README.md)と、[決定性有限オートマトンの状態数の計算下界](research-round-16/gale/affine-periods.md)。 |
| 03 | [3山 Global Fibonacci Nim の必敗局面分類問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/global-fibonacci-nim/) | [固定二山が6以下の全28通り](research-round-17/03-global-fibonacci/manuscript.md)を分類。[複数の勝ち手がある条件](research-round-20/games/handoff-03.md)も検討。 |
| 04 | [3山 Nim with a Pass の必敗局面分類問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/nim-with-pass/) | 三山を固定順で上位桁から同時に読み、先頭の零を許す決定性有限オートマトンには[Lean で2,216,447状態以上](research-round-16/pass/README.md)、[別の計算で144,252,265状態以上](research-round-16/pass/expanded/README.md)が必要。存在自体は未解決。 |
| 05 | [4文字 shuffle-square-free 無限語の存在問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/shuffle-squares/) | [半長437以上の shuffle square と半長2以上の通常平方を同時に避ける無限語](research-round-20/words/shuffle.md)。短い shuffle square は残る。 |
| 06 | [Mäkelä の短い abelian square 回避問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/makela/) | [公表語の検算](research-round-1/05-08/README.md)と[長さ3の因子に制限を加えた探索](research-round-20/words/README.md)。 |
| 07 | [二進語の abelian square 個数下界問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/few-abelian-squares/) | [01 と 10 の連結語の全因子で最小語を Lean で分類](lean/problem07-balanced-blocks/README.md)。長さ6以上は交互語のみ。[弱単峰なラン長](research-round-17/07-abelian/unimodal.md)と[各文字の個数をそろえたブロック列](research-round-20/words/period.md)の下界。 |
| 08 | [abelian cube が有限種類しかない二進無限語の存在問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/finite-abelian-cubes/) | [Uyar による肯定解の報告](https://aliuyar.dev/math/binary-abelian-cubes/)（外部証明の再検証は未実施）。本研究では[長さ3,749の有限例](research-round-1/08-proof/finite-bound.pdf)と[Dekking 固定点を短い二進語に写す方法の限界](research-round-20/words/codes.md)。 |
| 09 | [Sun の素数円順列問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/prime-circle/) | [指定した素数を避ける構成](problems/09-sun-prime-circle/notes.md)から、[十分大きいすべての $n$ で各辺の値を相異なる1〜3個の素数の積にする草稿](output/pdf/prime-circle.pdf)へ。 |
| 10 | [GPF-Tribonacci の最終周期性問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/gpf-tribonacci/) | [2の出現が有限回であることの Lean 証明](lean/workshop-api/README.md)、[素数和が連続する回数の上界](research-round-11/gpf-tribonacci/prime-sum-runs.md)、[最小前周期76・最小周期212の例](output/open-math-os/problem10/README.md)。一般の最終周期性は未解決。 |
| 11 | [Stanley数列 S(0,4) の増大度問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/stanley-sequence/) | [初期の計算例](research-round-4/games/stanley-next-check.log)と[既出の対が排除する整数の割合](research-round-20/games/README.md)の有限検査。 |
| 12 | [Van Eck 数列の全整数出現問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/van-eck/) | [成長に関する既知結果の整理](research-round-1/04-09-11-12/van-eck-limsup-idea.md)と[初出時刻に関する有限検査](research-round-20/games/README.md)。 |
| 13 | [Fool’s Solitaire の独立数下界問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/) | [半分予想の公開証明を追試](lean/solitaire-half-audit/README.md)。[木の Lean 証明](lean/problem13-all-trees/AllTrees.lean)、[一頂点を除くと森になる場合](review/apex.md)と[独立数が大きい場合](lean/edge-loss/Cover.md)の下界。[一回細分とハミルトン路](research-round-17/13-solitaire/subdivision.md)、[辺の削除で損失が起こる頻度](research-round-21/solitaire/README.md)。 |
| 14 | [平面グラフの girth 5 と good edge-labeling 存在問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/good-edge-labeling/) | [平面グラフでのカットによる還元と残る場合](sprint-p14-d3/sprint_report.md)。別の問いとして[全頂点数での最大辺数の第2項](research-round-21/labeling/gossip.md)を決定。[60頂点では174か175](research-round-20/geometry/bound14.md)。 |
| 15 | [Kupitz–Perles 型の平衡直線問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/balanced-lines/) | [Lim による一般予想の反証の報告](https://hexagonmath.org/2612.02568v1)がある。ここでは公表例の21点から[16点以上を残す24点配置](research-round-16/geometry/README.md)と、[15点を残し追加点に制限を置く場合](research-round-20/geometry/six15.md)。 |
| 16 | [立方体と正四面体の1段階 refolding 問題](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/cube-tetrahedron/) | [凸な共通展開図に関する形式化](lean/problem16-convex-unfolding/README.md)と[正四面体の展開図が満たす必要条件](research-round-20/geometry/area16.md)。 |

## 証明と検算の読み方

- **草稿**には証明の試みや未解決の箇所も含まれます。新規性や先行研究との関係は確認中です。研究記録の「等級A・B」は[個人の研究計画](RESEARCH_PLAN.md)で使う分類です。[編集上の評価](QUALITY.md)とは区別してください。
- **計算による確認**の範囲は各プログラムの入力条件に従います。有限の検査から一般の結論を導く場合には、有限範囲に帰着する論証も併せて読んでください。
- **Lean での検証**は記述した定義と定理が対象です。例えば第17巡の問題07と09では、主定理の証明に使う一部の補題を形式化しています。
- **AI の利用**　探索、執筆、コード作成、検算、論証の点検に Codex、Open Math OS、Claude などを使っています。記録中の「査読」「独立査読」には AI による再検討が含まれます。学術誌の査読を受けたことを意味しません。

## 出典とライセンス

このリポジトリは個人の研究記録です。問題文や出題の背景は[ワークショップの公式サイト](https://zushi-math-workshop.hora-algebra.chatgpt.site/)を参照してください。引用の際は、[この版の引用情報](CITATION.cff)に加え、原問の出典、参照したファイル名とコミット ID を併記してください。[初版 v1.0.0 の保存版](https://doi.org/10.5281/zenodo.25720830)には第29巡までを収録しています。

本リポジトリの独自の成果物には、内容に応じて次のライセンスを適用します。

| 対象 | ライセンス |
|---|---|
| 論文・研究ノート・解説などの文章と図表 | [CC BY 4.0](LICENSE-CC-BY-4.0)（[日本語の概要](https://creativecommons.org/licenses/by/4.0/deed.ja)） |
| 上記以外の成果物（Lean の形式証明、検算プログラム、計算データなど） | [Apache License 2.0](LICENSE) |

初版（第29巡まで、v1.0.0）を含め、過去に Apache License 2.0 で公開した版は引き続きその条件で利用できます。原問、引用文、参照先の論文など、第三者の資料の権利は各権利者に帰属します。
