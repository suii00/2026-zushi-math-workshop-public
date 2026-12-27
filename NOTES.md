# 研究の再開記録

## 2026-12-28　第28巡　問題13　半分予想で差三・半径二を解決

[三対の各対へ距離二以内の共通点があればよい](lean/edge-loss/RadiusTwo.md)。分岐点の試算で足りなかった54組を、切り口の変更と縮約の取り消しで解消した。独立の二盤で三対の選び直しと全初期穴からの最大残数を確かめた。次は中心から離れた対を許し、任意長の腕を通るマッチング辺で切る。

## 2026-12-28　第28巡　問題01　差124まで存在判定は最終周期的

[三山から得られる剰余類と保留位置の交わり](research-round-28/simplicial/Centers.md)を調べた。差109は解なしの証人を十分先で $2^{23}-2$ 以下に抑えた。差131は法 $2^{28}$ の15剰余類が残る。偶数位置の有無は両方とも確定した。正の解の高さには別の議論が要る。

## 2026-12-28　第28巡　問題13　最初の橋を渡った直後には戻れない

[単閉路の片側判定で十五点から反例](lean/solitaire-gain/BridgeDelay.md)。全体二十点以上の各点数で、始点を選び直しても指定した最適手順の橋の直後に合流できない。葉の枚数を緩めた逆検査と二十点の順検査で確認。ただし次の手の後には合流できて差は一駒。次は橋を含む区間を広げて選び直す。

## 2026-12-27　第27巡　最終検証と再現手順

[第27巡の結果と検算](research-round-27/README.md)から再開する。単閉路の四角形の一駒上界と階数四の葉二枚は解決した。次は葉数を制限しない共通の付け根まで距離三、または差三の半径二の二形。独立検算、Lean の七項目、従来の16検査を確認した。並行追試で出力が上書きされないよう26件の手順の作業場所を分け、28本のコンパイルと[最小盤の階数表](lean/solitaire-gain/SquareMinimum.md)の列数も確認した。

## 2026-12-27　第27巡　四テーマの検算と再開点

[各報告とコミットの対応、適用範囲、再現手順](research-round-27/README.md)を一か所に集めた。[証明のコードに依存しない検算](research-round-27/check_examples.py)で交換6,144件、四角形の同じ穴での終局620件、葉二枚で1,180件、差三の16点例、指定穴での18点の反例、六山の過渡の高さ84を確認した。次の中心課題は階数四で共通の付け根まで距離三、半分予想では半径二で残った二形である。

## 2026-12-27　第27巡　問題13　同じ二つの最大駒数で任意長の延長列

[二枚の葉を予約して同じ隣点集合に新点を結ぶ](lean/solitaire-gain/TwinChain.md)と、六穴から任意長の有限列を作れる。六〜八穴の非同型な盤で $o(n)$ 回の延長が可能な割合は 1 に収束する。線形回数の下界は仕切りの位置から求めた。次は上界を与える障害を探す。

## 2026-12-27　第27巡　問題13　六穴から七穴に移れる必要十分条件

[一点追加で二つの値を保てない六穴の盤](lean/solitaire-gain/SixExtension.md)は $(n-14)(n-11)$ 種類。可能なら次数二で足りる。追加点の型を束ねた証明のほか、十五〜十八点の全670種で自由な隣点を持つ新点を試した。次は何度続けて延ばせるかを調べる。

## 2026-12-27　第27巡　問題13　六〜八穴の最小盤と一点追加

[六穴4種、七穴9種、八穴1,254種](lean/solitaire-gain/SquareVertex.md)のどれも、一点追加で両方の駒数を保てない。八穴のうち345種だけは逆向きに一点除いて七穴に戻る。削除点集合を二方向で確認した。十六点六穴で延長できる例から、六穴の全分類に進む。

## 2026-12-27　第27巡　問題13　短い閉路で片側判定に任意の付属グラフを許す

[外での手の四文字を保存する判定](lean/solitaire-gain/CycleSide.md)で、三〜七角形の任意の一点および一部の複数点に大きさ無制限のグラフを付けられる。八角形では文字列を固定すると失敗する。次は外に実際に持ち上げられる列と、外の順を替えてよい場合を調べる。

## 2026-12-27　第27巡　問題13　七穴・八穴で二駒増の例の増え方を決定

[共存できない二型を同時に検査](lean/solitaire-gain/TwinGrowth.md)し、八穴の自由に増やせる型の上限を29から25に絞った。六・七・八穴の非同型数の主要項を決定。九穴以上では次数の下界が指数的に増える。次は五つの極大型で全ての穴数の上端を与えるかを調べる。

## 2026-12-27　第27巡　問題13　固定した穴数の全例を有限個の盤に帰着

[端点以外で開近傍の等しい点を各 $k$ 個に切り詰める](lean/solitaire-gain/TwinSeries.md)手証明を得た。点数と階数の二変数母関数は有理式になる。六穴は全係数を決定し、十五〜二十点の重複なしを照合した。次は非同型数を支配する組の数を調べる。

## 2026-12-27　第27巡　問題13　階数四の共通の付け根まで距離二を解決

[木の境界操作をコアの手順の途中へ挟む](lean/edge-loss/TwoStation.md)方法で、任意の木を許す範囲を広げた。三分割で 8,097,865 下端。996 件は残りのコアと全 270 表で検査した。次は D と U の各一文字の手順による十分条件を距離三以上で試す。

## 2026-12-27　第27巡　問題13　四角形の八穴で全点数の階数の範囲と上端を決定

[八穴の最小は十七点、上端は $3n-38$ で各点数一種類](lean/solitaire-gain/EightRank.md)。十七点では階数 4〜13 の 1,254 種類を原向きでも計算した。十八点以上では下端は 2。次は一点の追加・削除で穴数を一つずつ変えられるかを調べる。

## 2026-12-27　第27巡　問題13　四角形の最小性を閉路階数五でも照合

[距離に沿って森を拡張する方法](lean/solitaire-gain/SquareRank.md)で階数五の四〜十四点 7,531,914,906 件に二駒増なし。階数を固定しない結果と一致し、距離別の点数からも検査総数を再計算した。次は七、八穴の上端と最小例の違いを比べる。

## 2026-12-27　第27巡　問題13　差三で三対から等距離の中心があるとき

[中心から各対が距離二で相互距離が全て四](lean/edge-loss/ThreeShortArms.md)なら半分を残せる。七行 1,767,563 組で不足なし、三盤と指定集合 50,432 組を直接検算した。半径二では残る二形のうち (3,4,4) で近い二対への中間点を最大独立集合に残せない場合を調べる。

## 2026-12-27　第27巡　問題13　根の隣点に任意の木を付けた階数四の評価

[コアで付け根を空にするか最初に D を使う](lean/edge-loss/NeighborStation.md)ことで必要な余裕を 6 から 4 に下げた。18,873 偶奇の 4,815,314 下端で確認し、全操作が必要な検査は 73 件を二通りで追試した。次は距離二または付け根二か所。

## 2026-12-27　第27巡　問題13　指定根から道を通じて付属木の費用を抑える

[木の大きさや旧盤の階数を費用に入れない方法](lean/edge-loss/BranchRelay.md)。旧手順の前後だけに手を入れ、根の隣点で木を共有する場合には余裕の減少は高々6。270 表と 1,048 表の両方で計算し、旧盤四点までの別検査も実行。次は隣点で必要な余裕を階数四のコアで保証する。

## 2026-12-27　第27巡　問題01　全ての差で解がある合同類と多項式位置

[解のある合同類と三山の上界の有限判定](research-round-27/simplicial/Sampling.md)。十分大きい二冪を法にした正の 0,1 と十分先の 2 の類には解がある。非有界な上界の極限分布の裾も評価した。次は三山が非有界になる位置で五山の制約を使う。

## 2026-12-27　第27巡　問題01　道三山の例外数が上限に達する場合

[二進の境界をまたぐときの値](research-round-27/simplicial/Crossing.md)を小さい右剰余に対して決めた。差64までの例外数の傾きは16桁以降上限に一致する。次は差を制限せずに公式の三場合を導けるかを調べる。

## 2026-12-27　第27巡　問題01　解なしの証人が非有界になる場所を絞る

[道三山の値の大きな剰余類と Stern 数列](research-round-27/simplicial/Exceptional.md)を用いた。六山の解なしの証人が非有界なら、ある負の整数にあらゆる桁まで近づいても非有界になる。次は各候補の合同類で上界を試す。

## 2026-12-27　第27巡　問題13　同じ境界操作を保つ木の置換の限界

[全ての語で外側を変えない比較](lean/edge-loss/BranchReplace.md)を有限判定した。最大次数三でも、これより小さい全ての木との比較に失敗する無限族がある。十点までの検査と九点例での 200 比較を実行。次は実際に使う根操作列を絞り、外側も組み直す。

## 2026-12-27　第27巡　問題13　四角形の二駒増で最小点数と全最小例を決定

[閉路階数に制限を置かず十五点が最小で全十三種類](lean/solitaire-gain/SquareMinimum.md)。穴が九つ以上の残りの範囲は、削除後の独立集合を先に印して 177,271,506 回の検査で除外した。十行の印の数は母関数で再検。次は、十五点で鋭い階数の二次上界候補を点数全域で調べる。

## 2026-12-27　第27巡　問題13　階数四で根を共有する木を全て許す

[指定根で任意の木を接合](lean/edge-loss/RootStation.md)しても五分の一。根を避けられる場合のコアの余裕を調べ、1,251,301 件のうち 98 件は二通りで全操作を検算した。次は木の付け根と指定根のずれを扱う。

## 2026-12-27　第27巡　問題13　半分予想で遠い二対の間の距離を問わない

差三で[ある一対から他の両対までの距離が三以下](lean/edge-loss/CrossingArms.md)なら半分以上。腕をまたぐ辺の両側で 221,160 組を検査した。三対の選び直しが効く道と効かない分岐は、それぞれ十八点の全手順でも照合した。次は三本の腕の中央が三対の外にある場合。

## 2026-12-27　第27巡　問題13　線グラフの直径が四以下なら差三以下で半分

[交互六閉路でマッチングを反転](lean/edge-loss/TwoMatchedArms.md)する証明を得た。腕の内部に辺一本ずつを持つ[1,498,077組](lean/edge-loss/check_two_matched_arms.cpp)と[六閉路の18通り、十盤](lean/edge-loss/check_two_matched_arms_small.py)を通過。次は中央の対からの二つの距離だけで判定できるか。

## 2026-12-27　第27巡　問題13　差三で三対を追加三点以内でつなげる場合を完了

[内部辺を含む全域木からの分解](lean/edge-loss/ThreeConnectors.md)で最後の分岐三種を処理。[検査器](lean/edge-loss/check_three_connectors.cpp)で2,434,058組に不足なく、[六盤の別検算](lean/edge-loss/check_three_connectors_small.py)は全て五駒。次は四点を二点ずつに分けた腕。

## 2026-12-27　第27巡　問題01　任意の差で解ありの密度が正で、同時頻度も計算可能

[解なしを示す道五山の高さを抑える証明](research-round-27/simplicial/Density.md)を得た。任意の有限個の整数係数多項式位置で、解の有無の同時頻度が区間の始点に一様に収束する。[検算](research-round-27/simplicial/density.py)では三山43,180件、六山の解なし1,235件、多項式3,000件を照合。次は例外数の増分と高さの平均。

## 2026-12-27　第27巡　問題13　四角形で二駒増え、階数を点数の二次まで指定できる

[二部の間に道を埋め込む構成](lean/solitaire-gain/DenseSquare.md)と[560状態の到達不能証明](lean/solitaire-gain/check_dense_square.py)を得た。十八点以下の全35通りは正方向からも一致。$n\ge15$ で $2\le\beta\le4+\lfloor(n-11)^2/4\rfloor$ の全てに届く。次は八穴の場合に $\beta\le3n-38$ が必要かを調べる。

## 2026-12-27　第27巡　問題13　片腕が内部の一辺で他方の腕が外と組になる場合

[両側の三点と片側の三点、反対側の任意長](lean/edge-loss/InternalSplit.md)を解いた。[3,553,283組](lean/edge-loss/check_internal_split.cpp)に不足なし。[八盤の独立検算](lean/edge-loss/check_internal_split_small.py)も一致した。直径に関する[既出の系](lean/edge-loss/SplitJoin.md)に原問の二点以上を明記した。一点では最初から駒がない。次は星形で内部辺を含む三点。

## 2026-12-27　第27巡　問題13　七穴で可能な閉路階数の範囲と上端の二族

[任意の点数で七穴の階数を決定](lean/solitaire-gain/SevenRank.md)した。[1,542件の旧点の盤](lean/solitaire-gain/check_seven_rank.cpp)に対し、各新点の次数は三以下で、追加点の隣点の和集合を128通りに絞れた。[上端と下端の別検算](lean/solitaire-gain/check_seven_rank.py)で二族と低い三階数の例を確認。次は上端の A の点4に同じ隣点を持つ点を追加できるか。

## 2026-12-27　第27巡　問題13　閉路階数四で葉二枚以下の五分の一上界を完了

[コア内の根でも二本の道、共通の付け根、二股を処理](lean/edge-loss/TwinCore.md)した。[全48区分](lean/edge-loss/check_twin_core.cpp)を再実行し、5,910通りの偶奇、205,339,217件の全盤での検査が一致した。階数四の反例には葉が三枚以上必要。次は付属木の根操作と、空にできる付け根の組を一緒に選ぶ。

## 2026-12-27　第27巡　問題13　閉路階数四で葉二枚、根がコア外なら五分の一以下

[外根の全域証明](lean/edge-loss/TwinRoot.md)を得た。[66代表と13,817通りの偶奇](lean/edge-loss/check_twin_root.cpp)を処理し、[道766件と二股165件](lean/edge-loss/check_twin_finish.cpp)の全ての長さと根も通過した。[別検算](lean/edge-loss/check_twin_small.py)で二つの付け根と最大独立集合の必須点も確認した。次は根がコア内の場合の二本同時の余裕を使う。

## 2026-12-27　第27巡　問題13　七穴で十五点の九例を分類し、階数の範囲を拡大

[別の終局が示す必要な辺](lean/solitaire-gain/SevenEight.md)を使った。[七穴・八穴の手順の検査](lean/solitaire-gain/check_seven_eight.cpp)で十五点以下の二駒増は七穴の74件だけ。[通常の向きの検算と同型判定](lean/solitaire-gain/check_seven_eight.py)で九例に分かれ、追加点により二駒増の階数を $2\le\beta\le 2n-22$ に広げられた。次は七穴でこの上端を越せないか。

## 2026-12-27　第27巡　問題01　差75までを解き、周期が倍になる十二例を奇偶から説明

[境界で一か所だけ変わる場合の一般定理](research-round-27/simplicial/Parity.md)を得た。[差72,74の最小周期](research-round-27/simplicial/parity.cpp)は $2^{28}$。[小さい幅の5,509軌道](research-round-27/simplicial/defect.py)も検査。一か所の違いでも一般の貪欲法では三倍の因子が生じる。次は六山でこの因子が生じるか。

## 2026-12-27　第27巡　問題01　差と高さの処理順序を入れ替えて一億行を越す過渡を検査

[二つの順序が同じ解を与える証明](research-round-27/simplicial/Layers.md)を得た。[最初の2,097,152行での照合](research-round-27/simplicial/layers.cpp)と再帰状態の一致で差62,68,70,73,75の最小周期、差109,131の上限366〜375での最小周期 $2^{28}$ を確定した。次は高さ364と366での状態の違いが増幅される条件を調べる。

## 2026-12-27　第27巡　問題01　高さの上限による最小周期の十一段階の倍増

[高さごとの最小周期](research-round-27/simplicial/Ladder.md)を証明し、差109と131では上限362だけで $2^{27}$ が必要になった。[検査器](research-round-27/simplicial/ladder.cpp)でマスク七以外の一致と各高さの出現位置を検査。差51〜61、63〜67、69、71は上限なしの最小周期も確定した。次は高さ364の層で一致がどの時点から回復するか。

## 2026-12-27　第27巡　問題13　指定穴の損失が被覆数に達する木を全て分類

[中心の並びと葉数の必要十分条件](lean/edge-loss/HoleTightTree.md)を手で証明。被覆数 $q\ge4$ の最小点数は $\lfloor(7q-1)/2\rfloor$。$3D_h=n+1$ の木は五点と八点だけ。[十八点までの2,732,469根付き木](lean/edge-loss/check_hole_tight_tree.cpp)で等号531件が[構造からの別生成](lean/edge-loss/check_hole_tight_tree.py)と一致。次は損失が被覆数より一つ小さい場合に道からどこまで離れられるか。

## 2026-12-27　第27巡　問題13　内部の二辺が連続する四点と未被覆の端を含む三点

[遠い対の両端で同じ相手も許す定理](lean/edge-loss/ConsecutiveMatches.md)で隣接二対を扱った。[1,032,560組の検査](lean/edge-loss/check_consecutive_matches.cpp)は不足なし、三角形278記録も一致。[十五、十六点の四盤](lean/edge-loss/check_consecutive_matches_small.py)で短縮できず、全て五駒残せた。次は三対が離れた配置と、未被覆を解消できる場合の扱い。

## 2026-12-27　第27巡　問題13　隣接する二対の直前で一本をマッチする任意長の腕

[末端の二点で切る証明](lean/edge-loss/EndMatch.md)を得た。残る追加点を外へマッチできるとき、道・分岐の[993,674組](lean/edge-loss/check_end_match.cpp)で不足なし。[十六点と十八点の四盤](lean/edge-loss/check_end_match_small.py)では全ての三対の選び方でも末端の内部辺が必要。次は内部辺が連続する場合と未被覆点を含む場合。

## 2026-12-27　第27巡　問題13　向かいの辺が橋になる四角形で左右を独立に判定

[片側の三条件と最初の橋での合流](lean/solitaire-gain/SquareBridge.md)を証明。各側で辺が橋なら大きさを問わず、[有向辺付きの検査](lean/solitaire-gain/check_square_bridge.cpp)で九点までの全連結盤と十四点までの単閉路盤も通過。[別検算](lean/solitaire-gain/check_square_bridge_small.py)では始点に一点だけ加える方法の限界も確認。次は外部の点数を制限せず、閉路への出入りを記録して調べる。

## 2026-12-27　第27巡　問題13　四角形で二駒増えるなら六穴以上、六穴の全例を決定

[盤を手順から復元する分類](lean/solitaire-gain/SixHoles.md)を得た。[六穴の475,290列](lean/solitaire-gain/check_six_holes.cpp)で失敗は反転の二列だけ。[別検算](lean/solitaire-gain/check_six_holes.py)で余分な辺39本を除き、追加点をいくつ付けても396状態で一駒への不達を示した。次は七穴で、埋めようとする独立集合自体から追加辺を絞る。

## 2026-12-27　第27巡　問題13　指定穴の損失の三倍は十八点まで点数足す一以下

[接点と隣点の損失を組み合わせる証明](lean/edge-loss/HoleShift.md)で十二点の損失四を九盤に分類し、十四点の等号を除いた。[累計6,197,509件の検査](lean/edge-loss/check_hole_shift.cpp)と[十四点の候補69,632件の別検算](lean/edge-loss/check_hole_shift_small.py)を実行。次は十七点以上で等号穴が集まる可能性、特に木での等号を調べる。

## 2026-12-27　第27巡　問題13　三対をつなぐ最小の追加点の内部にマッチング辺がない場合を解決

[三本の腕の分岐](lean/edge-loss/StarJoin.md)で最後の形を解いた。[64,429,583組の結合](lean/edge-loss/check_star_join.cpp)で残る十三組は切り口を動かして全て回復し、[五盤の直接検算](lean/edge-loss/check_star_join_small.py)で各27通りの最大終局に届いた。次は最小の追加点集合の中にマッチング辺を取れる場合。

## 2026-12-27　第27巡　問題13　指定配置定理のクリークを四点まで小さくし例外を決定

[子の部分木から一駒と二駒を選ぶ帰納法](lean/edge-loss/FourCliques.md)で四点単独の穴戻し以外は指定できた。[十三盤の84,141組](lean/edge-loss/check_four_cliques.py)で照合。三点と四点を結ぶと指定に失敗する。次は三角形を含むときの最大終局数を調べる。

## 2026-12-27　第27巡　問題13　五点以上のクリークに分けられると指定穴から全独立集合に届く

[連結性しか仮定しない指定配置の定理](lean/edge-loss/CliqueReach.md)で、各クリークに穴を三つ以上残す非空配置を全て作れる。[元の盤での全手順の検査](lean/edge-loss/check_clique_reach.py)は205,821組で一致。四点のクリーク単独では初期穴への一駒戻しができない。次は複数のクリークを結んだときにこの例外を除けるか。

## 2026-12-27　第27巡　問題13　二対が隣接する形で第三の対までの距離を自由にする

[中央の対と追加点の交換](lean/edge-loss/AdjacentPairJoin.md)で腕の片方の長さが零の場合を処理した。最適な追加点集合の内部にマッチング辺がないと仮定する。[切り口を変えた582組](lean/edge-loss/check_adjacent_pair_join.cpp)に不足はなく、[十八点四盤](lean/edge-loss/check_adjacent_pair_join_small.py)で三対の交換も直接確認。次は三本の腕が追加点で集まる場合。

## 2026-12-27　第27巡　問題13　指定穴の損失について点数の上界を十五点まで証明

[二手で二点を除く補題](lean/edge-loss/HoleOrder.md)で最小反例を $n\equiv1\pmod3,\ 3D_h=n+2$ に絞った。[九点までの全盤と延長候補771,099件](lean/edge-loss/check_hole_order.cpp)の検査と[集合演算による別検算](lean/edge-loss/check_hole_order_small.py)で、十一点には等号もない。次はある点の全隣点が等号穴となる十四点以上の盤を調べる。

## 2026-12-27　第27巡　問題13　三対を結ぶ道と分岐で中央の両腕をどこまでも延ばせる条件

[両腕の定理](lean/edge-loss/LongJoin.md)で、特に道の全追加点を外にマッチできる場合は腕の長さと最適性が不要になった。[表の帰納](lean/edge-loss/check_long_join.cpp)では延長24,945件と結合1,402,070組を再検査、[八盤での直接検算](lean/edge-loss/check_long_join_small.py)ではいずれも追加二点までには短縮できない。次は二対が隣接する場合、三本の腕の分岐、腕の内部にマッチング辺がある場合。

## 2026-12-27　第27巡　問題01　差109では偶数でも解なし、差131では存在判定の周期に大きな下限

[道五山の解を三山の逆転から求める証明](research-round-27/simplicial/Inversions.md)と[六山の二つの反例](research-round-27/simplicial/Spikes.md)を得た。[上下からの計算](research-round-27/simplicial/inversions.py)で254行が合流し、[別の有限状態計算](research-round-27/simplicial/spikes.cpp)で50,921,472組を確認。差131の $h=256k+247$ では十分先で $k\equiv91\pmod{128}$ のときだけ解がある。次はこの差の全体の有界性と周期を調べる。

## 2026-12-27　第27巡　問題13　指定根を外した後の閉路階数が二以下なら葉数を問わず五分の一

[θ 型の外にある最も遠い接点を切る証明](lean/edge-loss/BranchApex.md)を得た。階数四で二連結なコアの分岐点に根がある場合を含む。[有限表の検査](lean/edge-loss/check_branch_apex.cpp)では2,149,131組のうち126組を切り直し、[直接検査](lean/edge-loss/check_branch_apex_small.py)も31,382入力で違反なし。次は根を消して階数三が残る場合を調べる。

## 2026-12-27　第27巡　問題01　道五山の両端が大きいとき、差253まで中央の全ての解を確定

[両端から中央を求める定理](research-round-27/simplicial/Middle.md)では任意の正の偶数差は十分先で解なし。差253までで中央が差を一つ超えるのは差13,49,193に限る。[原点からの直接計算](research-round-27/simplicial/middle.py)とも65,024件一致した。次はより大きな奇数差で、道三山に課した条件が常に成り立つかを調べる。

## 2026-12-27　第27巡　問題01　第192行で左端一個を取る手の省略規則が変わる

[第20巡の未決の問いへの反例](research-round-27/simplicial/Critical.md)を得た。高さが65536以上で法256の67なら省略しても変わらず、95なら変わる。[境界状態の一致と mex の比較](research-round-27/simplicial/critical.py)で第254行まで検査した。次は $3\cdot4^j$ のさらに先でどのビットが効くかを調べる。

## 2026-12-27　第27巡　問題13　差三で追加二点以内なら半分、直径二以下を含む

[三対の六点を八点以内で結ぶ定理](lean/edge-loss/SplitJoin.md)を得た。[道と分岐の結合](lean/edge-loss/check_split_join.cpp)は十一通りの計1,208,217組で不足零。[十一盤の独立検査](lean/edge-loss/check_split_join_small.py)で、両端に別の指定先を取れない十八点例も確認。次は三点以上介する腕と分岐にどの条件が必要かを調べる。

## 2026-12-27　第27巡　問題13　指定穴の損失の予想に反例、隣り合う穴の差の極限

[最大次数三の木の無限族](lean/edge-loss/HoleChain.md)で $6D_h-4\tau$ は非有界。二部グラフで穴を一辺ずらしたときの最大差は $n/3+O(1)$。[18・19・27点と旧配置4,200件の直接検算](lean/edge-loss/check_hole_chain.py)を実施。最小次数二・階数四の旧盤に木を足すと、旧最短手順の選び直しだけでは修復の超過が線形になる。次は一般の連結盤で $3D_h\le n+1$ が残るかを調べる。

## 2026-12-27　第27巡　問題01　差を制限せず最終周期を持つ等差数列を構成

[道五山で未使用の最小の差を埋める定理](research-round-27/simplicial/Powers.md)より、$d\ge2$ と $h\equiv-1\bmod 2^d$ で常に $t_d(h)\le2^{d-1}$。十分先ではより広い等差数列でよい。[六山からの検算](research-round-27/simplicial/powers.py)は道五山12,288行、差と高さ1,008組。次は $h+1$ の2冪因子が小さい場合を調べる。

## 2026-12-27　第27巡　問題01　道三山の欠番から道五山の必敗条件を得る

[道三山の正の偶数行に対する定理](research-round-27/simplicial/OneHole.md)と[欠番の証書](research-round-27/simplicial/one_hole.py)を示した。254以下の112行で高さ12032以降を保証。道五山747,264件と、偶数補題で1を引いたとき高位の重なりを処理する計算13,104件を確認した。次は1ビットが三つ以上立つ全偶数での欠番数を決める。

## 2026-12-27　第27巡　問題13　取り出しの分解と、交換後の D を末尾に置く証明

[駒と穴の履歴を色分けする補題](lean/solitaire-gain/BatchFactor.md)により、間に通常手を挟んだ $R_A,R_B$ で $A\subseteq B$ なら、交換後に $R_A$ を末尾に指定できる。包含を外すと五点の道で失敗。[全七点以下の跳躍列での構成の検査](lean/solitaire-gain/check_batch_factor.py)と五色の一万例を再生した。次は複数の取り出しから最後を指定する条件を探す。

## 2026-12-27　第27巡　問題13　八点の結合を中央の対の両側に一点ずつ置く二形に帰着

[隣り合う追加点の相手が別々の場合](lean/edge-loss/OuterJoin.md)を、指定先の補題と三対の交換で処理した。[三形の表](lean/edge-loss/check_outer_join.cpp)で星型の不足二件を切り直しで解消。[十六点四盤](lean/edge-loss/check_outer_join_small.py)の全六点集合と全初期穴を検算した。次は対の両端を使う道と片端だけを使う分岐を解く。

## 2026-12-27　第27巡　問題13　階数2・3・4で四角形の二駒増は十五点から

[四角形までの距離で盤を列挙](lean/solitaire-gain/SquareRank.md)し、三つの階数で十四点以下を除外。階数2と3で十五点の最小例は順に一種類と二種類。[逆向きの判定](lean/solitaire-gain/check_square_rank.cpp)と[距離列による件数、該当五件の順方向検算](lean/solitaire-gain/check_square_rank_hits.py)を照合した。次は階数を制限せずに小さい盤を除外できるか。

## 2026-12-27　第27巡　問題13　四角形の一般上界を初期穴まで含めて Lean で証明

[四角形の形式化](lean/solitaire-gain/SolitaireGain/Square.lean)は、同じ[規則](lean/solitaire-gain/SolitaireGain/Rules.lean)で四辺削除後に分かれる場合の任意の終局と、単閉路の場合の $F$ を直接扱う。[各定理と仮定の対応](lean/solitaire-gain/SharedSquare.md#5四角形の上界の形式化)を記した。Lean 4.33.1 で `lake build` と `lake env lean SolitaireGain.lean` が成功。追加四定理とも標準三公理のみ。反例族の到達不能性は別の計算機援用証明。次は向かいの辺が橋という条件だけで足りるかを調べる。

## 2026-12-27　第27巡　問題13　四角形の二駒増を閉路階数まで指定して作る

[15点以上で閉路階数2から $n-11$ まで](lean/solitaire-gain/SharedSquare.md#4閉路階数を指定する)を実現。辺を任意に足す範囲を決め、削除後は元の一列、削除前は全辺を足した盤での到達不能性を用いる。[749列の検査器](lean/solitaire-gain/check_square_twins.py)で同じ隣点を持つ群の占有も同時に抑えた。次はより小さい例とより大きな階数を調べる。

## 2026-12-27　第27巡　問題13　取り出しの交換と D・U の到達関係を Lean で検証

[形式化](lean/solitaire-gain/SolitaireGain/RemovalSwap.lean)は操作に任意のラベルを付け、通常手の多重集合を保つ。[証明との対応](lean/solitaire-gain/RemovalSwap.md#5lean-で検証した範囲)を記録した。Lean 4.33.1 で `lake build` と `lake env lean SolitaireGain.lean` が通り、三定理とも標準三公理のみ。次は四成分を独立に動かす部分と四角形の結論をつなぐ。

## 2026-12-27　第27巡　問題01　任意の差への周期の制約

[同時に減らせない二山を動かすときの貪欲マッチング](research-round-27/simplicial/Frontier.md)を比較交換だけで記述。固定した山の総数が $s$ なら、下層の共通周期からの倍率は高々 $2s$ 点のある置換の位数を割り、過渡の追加は下層の一巡を単位に $O(s^5)$ 回以内。六山の各差では有界性と最終周期性が同値。[別の漸化式との照合](research-round-27/simplicial/frontier.py)で15,204,352局面が一致。次は全ての差での有界性と、周期に奇素因子が残るか。

## 2026-12-27　第27巡　問題13　旧盤の一点から葉を二枚ずつ付ける費用

[同じ付け根に葉を二枚加える局所費用](lean/edge-loss/ForkLocal.md)は、旧盤に葉があっても $5d-n$ の単位で13以下。最小次数、旧配置、分岐位置による八欄の上界は全て鋭い。[局所探索](lean/edge-loss/check_fork_local.py)と[全辺を使う別検査](lean/edge-loss/check_fork_local_small.py)で達成例と小盤10,200条件を確認。付け根ごとに葉を対にすれば任意枚数に使える。次は異なる付け根の双方の占有を旧手順で調整する。

## 2026-12-27　第27巡　問題13　半分予想で三対を結ぶマッチングの一辺

[六点を除いた盤の最大マッチングの一辺で三対がつながる場合](lean/edge-loss/MatchedJoin.md)は $2F\ge\alpha$。初期穴を一つ先の腕に取る。[道・分岐・星型の検査](lean/edge-loss/check_matched_join.cpp)で全763,158組が成功し、[局所記録1,915件と十二盤](lean/edge-loss/check_matched_join_small.py)を照合した。二点に一枚ずつ葉を付けた十六点例では、三対を取り替えても同じ帰着はできない。次は二点を別々に組む場合と離れた二点の場合。

## 2026-12-27　第27巡　問題13　四角形での結論の限界

[他の閉路と辺を共有しない四角形なら一駒増が上限](lean/solitaire-gain/SharedSquare.md)。初期穴も保てる。一方、向かいの辺を長さ6以上の偶閉路と共有させた二部グラフで二駒増える。最初の例は15点で $7\to9$、葉を増やして全ての点数に延ばせる。[534列の閉包と独立検査](lean/solitaire-gain/check_shared_square.py)に加え、共通化した奇数長の799列も再検査した。次は階数二での最小性と、向かいの辺が橋のままである場合を調べる。

## 2026-12-27　第27巡　問題01　差50までの最小周期と存在判定

[過渡長・最小周期・最大値](research-round-27/simplicial/Bands.md)を差50まで決定。差10→11、28→29で周期が半減する。差30では必敗の高さの最大196を調べても、隣の1を消す手を含む証書には209が必要。[検査器](research-round-27/simplicial/bands.cpp)の状態が196608段後に一致し、別の合法手列挙と44,494,848局面で照合。次は任意の差で高さの上界をどう保証するか。

## 2026-12-27　第27巡　問題01　六山の上界と等号の分類

[必敗局面では一山が非隣接の三山の和を超えない](research-round-27/simplicial/Boundary.md)。等号の場合を二つに分類した。全山が正なら不等号は厳密である。一つおきに1のとき、残る三山には三角不等式が必要。[独立検査](research-round-27/simplicial/boundary.py)で高さ14までの11,390,625局面と照合した。次は和より一つだけ小さい境界と、差7以降の最終周期を調べる。

## 2026-12-27　第27巡　問題13　二股の枝で根をどこへ移してもよい条件

[根を移すときの最良保証](lean/edge-loss/ForkTransfer.md)は、初手 D で旧根が空・占有なら順に 2, 4、U なら 5, 11。旧盤の閉路階数と葉数を問わない。[列の再生](lean/edge-loss/check_fork_transfer.cpp)と[小例の全探索](lean/edge-loss/check_fork_transfer_small.py)で検証した。値の鋭さは旧手順をまとめて再生して独立数の増分を枝だけで抑える方法に限る。次は階数四のコアでこの条件に届かない例を調べる。

## 2026-12-27　第27巡　問題13　取り出し順の一般定理と四角形の解決

[一斉に取り出す集合を任意の順に並べ替えられる](lean/solitaire-gain/RemovalSwap.md)。初期配置と最終配置、通常手の多重集合を全て保つ。後ろから取り出しをまとめ、着地点の状態に合わせて二通りに戻す。[手順再生](lean/solitaire-gain/check_removal_swap.py)で七点までと、合併や初手固定ができない例も確認した。`DU` と `UD` の到達関係が一致し、[四角形の帰着](lean/solitaire-gain/SquareTree.md)で閉路長の分類が決着した。次は別の閉路と交わる場合と、最後の D を固定できるかを調べる。

## 2026-12-27　第26巡　問題13　四角形と根付き木の操作順

[D と U の順を交換できれば二駒増はない](lean/solitaire-gain/SquareTree.md)。[十三点までの根付き木20,299本](lean/solitaire-gain/check_square_tree.cpp)で全配置対を調べ、二駒増には削除辺の一端の外に十三点以上が必要と分かった。根を再び埋められない枝の形を任意の大きさで分類し、[小さい木での別計算](lean/solitaire-gain/square_trees.py)も行った。次は再補給できる木で交換条件を証明するか、その反例を探す。

## 2026-12-27　第26巡　問題13　差三で六端点をあと一点以内でつなげる全場合

[二点の補題と三対の選び直し](lean/edge-loss/TwoMarks.md)で、七点の道から指定条件を外し、分岐でも半分を証明した。[三つの切り口の有限検査](lean/edge-loss/check_two_marks.cpp)と、[旧条件から外れる十二盤と選び直しの二例](lean/edge-loss/check_two_marks_small.py)を検算した。次は補助点二つの間の辺をマッチングに使える場合。

## 2026-12-27　第26巡　問題13　四角形で二駒増に必要な枝

[枝ごとに手順を入れ替える](lean/solitaire-gain/SquareGain.md)と、削除辺の一端には四角形の外に少なくとも三点が必要で、その端から外への隣点が一つなら四点以上必要になる。[八つの入替えと十四点例](lean/solitaire-gain/check_square_gain.py)で、三手以内の合流を要求する方法の限界も確認した。次は外から端点を越えて入った後、向かいの辺を使うまでを調べる。

## 2026-12-27　第26巡　問題13　二駒増の可否が残る閉路長は4だけ

[奇数長の構成](lean/solitaire-gain/OddCycleGain.md)で、九以上の奇数長をまとめて扱った。七つの初期型から[一手で移っても外に出ない799列](lean/solitaire-gain/check_odd_cycle.py)を得て、一駒への到達を排除した。前項と合わせて閉路長3と5以上の全てで二駒増が可能。次は四角形の各頂点に付く木の手を調べる。

## 2026-12-27　第26巡　問題13　偶数長の閉路の構成と最小例

[長さ $k=2m\ge6$ の閉路に七点を足す構成](lean/solitaire-gain/CycleGain.md)で、一辺削除による $m+3$ 駒から $m+5$ 駒への増加を手で示した。[閉路長別の列挙](lean/solitaire-gain/check_cycle_gain.cpp)と[個数と達成例の検算](lean/solitaire-gain/check_cycle_counts.py)では七角形・八角形の最小例は各十五点、四角形は二十点以下で該当なし。七角形では五角形と同じ枝の付け方で一駒しか増えない。次は奇数長を伸ばせる別の配置を探す。

## 2026-12-27　第26巡　問題13　階数4で葉一枚なら任意の根で五分の一以下

[コア内の根](lean/edge-loss/LeafCore.md)を解決し、[コア外の根](lean/edge-loss/LeafRoot.md)と合わせて葉一枚の全場合を覆った。余裕が12あれば付け根は自由になる。63代表のうちで残る偶奇13,085通りを[独立数の別計算](lean/edge-loss/check_core_parity.py)で照合し、[手順の再生](lean/edge-loss/check_leaf_core.cpp)と偶数点ずつの延長で全ての長さを確認した。次は葉二枚で全体79点以下、コア外30点以下を調べる。

## 2026-12-27　第26巡　問題13　道を付けた後の修復費用

[最小次数二以上の盤の局所補題](lean/edge-loss/LeafLocal.md)で、付け根が空なら超過の増分を2に抑えた。一方、十点の旧盤の指定した最短手順の後から三点の道を処理すると、根操作を再び許しても増分3が必要。全盤で解き直すと増分は0である。[全局面探索と手順再生](lean/edge-loss/check_leaf_local.py)で確認した。次は付け根ごとに旧手順を選び直す範囲を絞る。

## 2026-12-27　第26巡　問題13　階数4・葉1枚で根がコア外の全場合

[初手 D を橋の上に移す方法](lean/edge-loss/LeafRoot.md)と [C++ の手順再生](lean/edge-loss/check_leaf_root.cpp)により、根が付けた道のどの点でも $5d\le n$。コアでの初手 U を使い続けると、[局所的に短縮](lean/edge-loss/check_arm_change.py)しても37条件で超過3が残った。初手を選び直し、移植しなかった31件は道を付けて3,720通り調べた。次はコア内の根で、任意の付け根に使える余裕を測る。

## 2026-12-27　第26巡　問題01　差5と6の周期と過渡

[差5・6でも全ての高さを判定](research-round-26/simplicial/Tail.md)できた。最小の最終周期はともに256。必敗にする高さの最大値は差5で66、差6で40、周期に入るとそれぞれ42、33である。[検査器](research-round-26/simplicial/tail.py)で幅を小さくしたまま閉包を確認し、過渡部分の6行と13行を広げた。次は一般の差で、高さの打ち切りから漏れる行がどの上限でも正の密度で現れるかを調べる。

## 2026-12-27　第26巡　問題01　一つおきに高さ1の六山

[差ごとの分類](research-round-26/simplicial/README.md)で $(1,b,1,u,1,v)$ の $|u-v|\le4$ について必敗となる $b$ を全域で決めた。差1では高さ32が一度は必要で、最終周期64に入ってからの最大は24。[二通りの検算](research-round-26/simplicial/gaps.cpp)で差1の履歴に差4の一ビットを足せば将来の出力が決まることも確認した。差5では35が現れる。次は周期に入る前だけ探索の上限を広げられるかを試す。

## 2026-12-27　問題13　公開表から単閉路グラフで二駒増える辺を抽出

[先行研究との照合](lean/solitaire-gain/literature/report.md)で、Harish の公開表に短報の九〜十四点の各盤と削除後の木の値があることを確認した。四〜十四点の非同型な単閉路グラフ61,130盤で、閉路辺256,044本のうち443盤452本が二駒増。五角形と六角形でも達成する。[同型と全数の検査](lean/solitaire-gain/check_atlas.py)と[初期穴別の再計算](lean/solitaire-gain/replay_atlas.cpp)を行った。差の集計は今回の計算。次は[引用案](lean/solitaire-gain/hexagon/README.md#引用を補う候補)を検討し、公開表に付随する原稿の本文が入手できれば一般定理の有無を照合する。

## 2026-12-27　問題13　二手で終われる局面でも四手かかる続きがある

九点の木の終局で辺を戻すと、[追加二手が四通り、三手が四通り、四手が二通り](lean/solitaire-gain/hexagon/README.md#二手で終わる続きの選び方)ある。上界には短い続きの存在で足りる。九〜十五点の構成例で二実装の最大駒数が一致した。[Lean の二つの版](lean/solitaire-gain/hexagon/README.md#二つの-lean-プロジェクトと検証範囲)を再生し、短報用の 4.33.1 では一般上界と九点の等号例を確認した。次は[同じ跳び返しを使うワークショップメモと削除後の木の既知の式](lean/solitaire-gain/hexagon/README.md#引用を補う候補)を短報でどう参照するか決める。

## 2026-12-27　問題13　九点の盤で初手七通りと六局面を区別する

[日本語の教材](output/html/solitaire-gain-ja.html)で、一辺を戻して必要になる二手、五駒の候補を絞る四辺、駒と穴を交換した後の手順を順に追えるようにした。九点の四駒開始では $(0,5,6)$ と $(5,0,6)$ が同じ配置を生むため、初手七通りに対して直後の配置は六通り。どの続きも二駒か三駒で止まる。教材の盤と[別実装の結果を照合](lean/solitaire-gain/README.md#html-の盤と手順)し、九〜十三点で削除前後の最大駒数を再現した。次は教材の記述練習で、二手上界と四駒からの逆向きの論証を自分で説明できる範囲を確かめる。

## 2026-12-27　問題13　四駒開始と一穴開始を区別して英語短報を再検証

[原稿](lean/solitaire-gain/hexagon/main.tex)と[二ページの PDF](output/pdf/solitaire-gain.pdf)で、逆向きの表の結論を四点 $C$ にだけ駒を置いた場合に限定して書いた。九点の削除前の盤で 0 だけを空けると、[七手で一駒にする手順](lean/solitaire-gain/hexagon/README.md)もある。[別実装](lean/solitaire-gain/check_example.py)で九〜十三点の全初期穴を調べ、最大駒数は削除前 $n-5$、削除後 $n-3$ と再現した。同じ検査で $C$ からの全遷移が表に一致し、二駒か三駒で止まることを確認した。任意の $n\ge9$ に対する証明は本文第2節による。

Lean 4.33.1 で上界と九点の例を再生した。原稿には問題の由来、謝辞、AI の役割と Lean の範囲を記し、pdfLaTeX で単独のソースから組版した。次は人が確認した範囲を明確にし、一般の葉の数に対する表の形式化を検討する。

## 2026-12-27　問題13　四つの穴から二駒差の等号例を読む

[英語原稿](lean/solitaire-gain/hexagon/main.tex)と[図入りの二ページ](output/pdf/solitaire-gain.pdf)に、一辺を消しても連結な場合の二駒上界と九点以上の等号例をまとめた。[元の族](lean/edge-loss/Reverse.md)で 1 に付く葉を一枚に固定すると、互いに素な四辺 $07,18,23,56$ から、終局の穴が四つなら対称性を除いて $0,1,3,5$ に限られる。駒と穴を入れ替えた初手を四行の表にすると、葉をいくら増やしても一駒まで減らせないことが分かる。

[原稿の読み方と組版手順](lean/solitaire-gain/hexagon/README.md)を添えた。pdfLaTeX で単独のソースから二度組版し、[Lean の上界と九点の例](lean/solitaire-gain/README.md)の再生と [C++ の検算](lean/edge-loss/Reverse.md)も通った。次は表の四行を、0 に付く追加の葉を任意有限個として形式化する。

## 2026-12-27　問題13　一辺削除で増える駒数

[二駒の上界](lean/solitaire-gain/README.md)を Prove2Me の Lean 4.33.1 環境向けに切り出した。連結な全域部分グラフの比較から、一本の辺を削除しても連結な場合に $F(G-e)\le F(G)+2$ を導いた。[九点の等号例](lean/solitaire-gain/SolitaireGain/Nine.lean)も同じ定義で形式化した。削除前は逆にたどっても十七局面で閉じるため五駒以上残せず、削除後は二手で六駒残る。五定理の依存は標準三公理のみ。

[英語の説明](lean/solitaire-gain/Mission.md)と[命題・解答の型の照合](lean/solitaire-gain/prepare.py)を用意した。一般上界と九点での達成を別の目標として五組全てをローカルで検査した。次の数学的な課題は[九点以上の族](lean/edge-loss/Reverse.md)で葉の数にかかわらず削除前に独立数まで残せないことを、補集合からの手順を使って形式化すること。

## 2026-12-26　第25巡　問題13　半分予想、手数超過、損失辺の分布

### 到達点と再開先

有限単純無向連結グラフで、点数を $n$、独立数を $\alpha$、最小頂点被覆数を $\tau=n-\alpha$、最大マッチング数を $\nu$ とする。原問では $n\ge2$ とし、初期穴を選んで残せる最大駒数を $F$ と書く。[一成分の問題](lean/edge-loss/Slope.md)では根を指定し、満杯から独立な配置までの最少手数を $m$ とする。内部の跳躍と根での四操作を許し、根を埋める操作だけを数えない。超過は $d=m+\alpha-n$。

| 問い | 得た結果 | 次に調べること |
|---|---|---|
| 原問の $2F\ge\alpha$ | [差 $t=\tau-\nu$ が二以下なら成立](lean/edge-loss/AllTwoGaps.md)。差三でも[三対の六点が連結](lean/edge-loss/ConnectedPairs.md)などの場合は成立。 | [三対に接する一点を使う証明](lean/edge-loss/ThreePairHub.md)を、分岐点から各対への道の長さが異なる場合に広げる。 |
| [損失幅と頂点数を同時に増やすときの係数](lean/edge-loss/Joint.md) | [$3+1/4482\le\gamma\le5$](lean/edge-loss/Margin.md)。$\gamma=5$ は任意の根付き連結盤での $5d\le n$ と同値。 | 通常の対が少ない場合の下限と、切った辺を戻す際の終点の修正。 |
| $5d\le n$ の範囲 | [サボテン全体](lean/edge-loss/CactusAll.md)と[閉路階数三以下](lean/edge-loss/Tricyclic.md)で成立。[階数四で葉がなければ](lean/edge-loss/RankFourLeafless.md) $5d<n$。 | [階数四で葉が一枚](lean/edge-loss/RankFourLeaves.md)なら、反例は全体で 64 点以下、2-コアの外で 15 点以下。この範囲は未決。 |
| [一辺の削除による損失](research-round-25/solitaire/README.md) | 削除の前後で連結性を保ち、該当する辺が何本あっても一盤を一回と数えた。黄金比の次の項の振動と、損失を起こす辺の本数の分布を英語稿二本にまとめた。 | 整数境界での二本の確率と、[二形の外](lean/edge-loss/ThirdRelative.md)で閾値が小さい場合の相対誤差。 |

### 半分予想と一般の係数

原問の[半分下界](lean/edge-loss/AllTwoGaps.md)を最小頂点被覆数と最大マッチング数の差が二以下の全連結盤（二点以上）に拡張した。二点以下を除いて二部グラフになる場合を含む。

差三でも [被覆内の三対の六点が連結](lean/edge-loss/ConnectedPairs.md)なら半分に届く。さらに[三対全てに接する一点がある場合](lean/edge-loss/ThreePairHub.md)も解けた。二対が隣り合い、残りとつなぐのに別の点が要る場合でも、[七点の道で三つの指定ができる場合](lean/edge-loss/SevenPath.md)まで進んだ。[24 盤の検査](lean/edge-loss/check_seven_path_small.py)では最大独立集合とマッチングを明示し、交換に使う集合の独立性と三つの指定も確認した。一方で[被覆内の対を並べた道で片端と偶数番に異なる目標を指定できれば](lean/edge-loss/MarkedPath.md)、差がいくら大きくても半分に届く。端の余分な指定を外せるかが残る。

一般の連結盤での予想と、係数が 5 かはまだ未決。[独立集合の隣だけで抑える方法](lean/edge-loss/NeighbourLoss.md)で全ての初期穴で $F_h\ge\alpha-\nu$ を証明した。[一点に集めた盤の手数の射影](lean/edge-loss/EdgeLoss/Margin.lean)を Lean で検証した。同じ成分を複数つなぐと $2d\le\alpha+5t$ も得られ、一般の係数の下限を $13/5$ に改善した。さらに[未被覆点を木に付ける方法](lean/edge-loss/MatchedLeaves.md)により $9d\le5\nu+15t$ と下限 $83/30$ を得た。[未被覆点を下に送る方法](lean/edge-loss/WeightedGap.md)でさらに $4d\le3(n-\alpha)$ と下限 $17/6$ を得た。

[マッチングに入る点の重みを増やす](lean/edge-loss/Ninth.md)と $6d\le4\nu+5t$ となり、一般の下限は $29/10$ に上がる。一辺削除の損失も $\lfloor(10n-10)/29\rfloor$ 以下。[増加路がないことを使って](lean/edge-loss/Alternating.md)さらに $6d\le4(n-\alpha)+\lfloor t/2\rfloor$ と下限 $53/18$ を得た。一辺削除の損失には $\lfloor(18n-6)/53\rfloor$ も使える。[交互道が入る向きを区別する](lean/edge-loss/Active.md)と $16d\le11(n-\alpha)$、一般の下限 $65/22$、一辺削除の損失に $\lfloor(22n-10)/65\rfloor$ を得た。

[分岐の情報を使う](lean/edge-loss/ForkThird.md)と四対以上の強連結成分に残った加点も消せる。任意の根で $6d\le4(n-\alpha)$ と $3d\le n$、従って $3\le\gamma\le5$。有限盤で $3(\alpha-F)+1\le n$ となり、$3\alpha\ge4(n-\alpha)-4$ なら半分を残せる。[根を避けられるかで手順を変える](lean/edge-loss/StrictThird.md)と $3d+1\le n$。

さらに[通常の対の数に比例する余裕](lean/edge-loss/Margin.md)で $3+1/4482\le\gamma\le5$ を得た。根を除いた後の孤立点を残す手順も使うと $n\ge2$ で $3d+2\le n$。[根で回収できる余裕](lean/edge-loss/Origin.md)を調べると、二点以上なら $6\cdot560d+(2\nu-\tau)+774\le4\cdot560\tau$。極限の下限は変わらない。

木の帰納の第二種の表は 57 段階で消滅した。段階間の省略を止めて 144,388,474 入力を処理した追試でも各段階の表数と最大負荷が一致した。さらに[省略した全入力の証拠を照合](lean/edge-loss/audit_margin.py)し、137,817,397 件の各入力で基本表を一段上回るか、記録なしの第一種へ戻れることを確認した。[Lean](lean/edge-loss/EdgeLoss/Margin.lean) で射影、定数を外す議論、不等式の結合を検証した。

### 閉路階数で分けた証明と反例の範囲

- **[閉路階数 3 まで](lean/edge-loss/Tricyclic.md)。** [サボテン](lean/edge-loss/CactusTwo.md)、[θ 型の分岐点](lean/edge-loss/ThetaBranch.md)と[道の内点](lean/edge-loss/Theta.md)を合わせ、任意の根で $5d\le n$。[分岐点を共有する道が何本あっても](lean/edge-loss/ParallelPaths.md)同じ上界を得た。[各辺に六点以上を入れて細分したグラフ](lean/edge-loss/CactusEars.md)なら、元のグラフに制限を設けず厳密な不等式が成り立つ。有限個の表を用いた帰納法で、位数制限はない。前巡の[十五点の手順](lean/edge-loss/UnicyclicSharp.md)の不合法な跳躍を訂正し、二盤の最適値と手順を再検査した。[三例の照合](lean/edge-loss/check_fifteen.py)では三閉路盤で番号 3 と 4 を交換し、C++ の辺集合でも九手を再生した。八組の厳密不等式の帰結にも五点の枝の例外を明記した。単閉路で $5d=n-1$ が無限に続くという記述を訂正し、[最大位数 36](lean/edge-loss/CactusRank.md) を証明した。
- **三つのサボテンの接続。** [四辺でつなぐ場合](lean/edge-loss/TricyclicContact.md)に $5d\le n$ を示した。例えば $K_4$ の一辺を一回、残りを任意回細分し、その一回細分した点から付属木を経由して根に至る場合を含む。[片方の接点数の制限を外す](lean/edge-loss/ContactSets.md)と、細分しない辺の一端から橋だけで根に至る場合も含む。[二連結で閉路階数 3 の道の両端から二辺以上離れた内点](lean/edge-loss/DistantPath.md)も解決した。[木と二つのサボテンを五辺で結ぶ場合](lean/edge-loss/ThreeContacts.md)も、根に近い側から木に一本、遠い側から三本なら解決した。[別の閉路を一つ経由して根に向かう場合](lean/edge-loss/LoopPath.md)も解決した。これで閉路階数 3 の全ての連結盤と指定根が覆われる。一般の上界に反例があるなら閉路階数は少なくとも 4 である。
- **階数四の二連結盤。** [階数四の二連結ブロックの核](lean/edge-loss/RankFourKernels.md)を 17 種類に分類した。6 種類は任意の付属木、さらに 6 種類は少なくとも付属木がなければ全細分で上界を得た。[偶奇の判定](lean/edge-loss/check_rank_four_parity.py)は 2,240 列を 4,480 盤と照合。三角柱と完全二部グラフ $K_{3,3}$、ほか 3 種類の一部の偶奇がこの段階で残った。
- **道の追加と延長。** [根を保ったまま道を加える手順](lean/edge-loss/EarThree.md)で $d$ の増加は高々 3。階数三以下から道を $j$ 本加えて内点数の合計が $15j$ 以上なら $5d\le n$。追加の跳躍 559,979,748 手を小盤で検査した。[任意の長さの跳躍列と例外の場合の必須性](lean/edge-loss/EarAudit.md)を Lean で証明し、端点の 24 通りを別に調べた。[一度だけ使い、飛び越した点が最後も空く辺](lean/edge-loss/Stretch.md)は、同時に偶数点ずつ延ばしても手順から得る $d$ の上界を保てる。
- **二連結盤の全細分。** [階数四の二連結盤で反例があれば 16〜99 点](lean/edge-loss/RankFourSize.md)に帰着した後、別に[全 17 核で任意の細分・任意の根に対して $5d\le n-1$ かつ $d\le10$](lean/edge-loss/RankFourStretch.md) を示した。根の位置 86 通り、偶奇 34,272 組を 6,251,579 手順で覆い、全 83,705,594 跳躍と分割を再検証した。[別の検査](lean/edge-loss/RankFourCount.md)では点数による帰着で残る根付き同型類を 6,094,222,840 件と数え、16〜24 点と 80〜99 点の 10,986,932 件を直接再生した。
- **橋や切断点のある盤。** [葉のない 25 点のサボテン](lean/edge-loss/TwoU.md)では、初手で根と隣点をともに空ける U を使い、その後は普通の跳躍だけなら 16 手、U を二回まで許せば 15 手、全操作で 14 手が最少となる。[階数四で葉のない全連結盤](lean/edge-loss/RankFourLeafless.md)で根ごとに $5d\le n-1$ と $d\le10$ を得た。切断点を許した追加 94 核と合わせて 111 核、手順 19,996,951 件、跳躍 274,721,991 回を検証。途中にもう一度 U を使う手順が四件あった。階数四の反例には少なくとも一枚の葉が要る。
- **葉を許す場合。** [深さ優先探索の木を使う](lean/edge-loss/LeafBound.md)と、根以外の葉の数 $\ell$ と閉路階数 $\beta$ から二点以上の任意の連結盤で $d\le3(\ell-1)+5\beta$ を得る。[二回目の U を一手余分に払って省く](lean/edge-loss/RankFourLeaves.md)と、階数四で根を含めた葉の数を $L$ として、任意の根で $d\le10+3L$。葉が一枚なら反例は高々 64 点かつ 2-コアの外は 15 点以下である。[任意長に広げる分割と手数の算術](lean/edge-loss/StretchCover.md)を Lean で証明した。全列の検査は C++ による。次は付属木を一つ持つ盤で、延長に使う辺と終点の空点を確保できるか調べる。

### 閉路階数に上限を置かない証明

- **二点の削除。** [表の上限を 14 に上げる](lean/edge-loss/WideContacts.md)と、遠い根を避けられるか両方の付属部分が二点以上なら、両側の接点数に制限は要らない。[接点を一つ切り離す](lean/edge-loss/PeelContact.md)と遠い側が二点以上だけでもよい。[指定根とその隣の一点を除くとサボテンの森](lean/edge-loss/AdjacentDeletion.md)なら、成分数と接点数に制限なく $5d\le n$。この場合に根を橋の先に移せるかが残る。
- **サボテンと追加点。** [任意のサボテン](lean/edge-loss/CactusAll.md)で $5d\le n$ と八通りの巡回組を示した。等号には根が葉で全ての最大独立集合に入ることが必要。[サボテンの森に一点を加えた場合](lean/edge-loss/CactusApex.md)にも、根がその点か[橋だけを何本か渡った先](lean/edge-loss/CactusStems.md)、または[閉路上でもその点の隣点など](lean/edge-loss/CactusCross.md)なら $5d\le n$。追加点が独立数に必須でないときは、[根のある閉路を先に通る場合](lean/edge-loss/CactusEntry.md)も加わった。[途中の長い閉路の処理](lean/edge-loss/CactusCorridor.md)を経て、[どの閉路列も通れる](lean/edge-loss/CactusRoutes.md)と示した。この段階で残ったのは、追加点に非隣接で、削除後の盤での必須の葉を根とする場合。さらに[橋だけで二つの接点に至る場合](lean/edge-loss/CactusFork.md)も解決した。特に独立数を変えずに一点を除いて森になるなら全ての根で成り立つ。
- **根までの経路。** [追加点から根へ最初に橋を渡る場合](lean/edge-loss/CactusGraft.md)は、追加点が必須でもその先に任意個の閉路を許せる。[二つの接点の分岐が閉路上にある場合](lean/edge-loss/CactusMeeting.md)も、追加点を避けられ、根の属する成分内で二接点が橋だけで結ばれればよい。二接点を分ける閉路も、印の間の弧に内点六つを取れれば扱える。[三角形](lean/edge-loss/CactusSeparation.md)と[四閉路](lean/edge-loss/CactusFourMarks.md)はこの条件なしで何個でもよい。さらに[長い弧と六閉路の一型を処理](lean/edge-loss/CactusOptional.md)して、独立数を保って一点を除くとサボテンの森になる場合を全ての指定根で解決した。
- **追加点を避けられない場合。** [二成分以上に分かれるとき](lean/edge-loss/CactusDetached.md)は追加点が必須でもよい。[一点を除くと森になる盤](lean/edge-loss/CactusWood.md)でも全根で $5d\le n$。橋だけで全接点か五接点に行ける場合を含む。[互いに隣接しない五接点が次数二以上で閉路外](lean/edge-loss/CactusLinked.md)なら、根までの途中で閉路を通ってもよい。[接点を通る閉路の切断](lean/edge-loss/CactusWideMarks.md)で、次数二以上の接点が九つあり全閉路が 49 点以上なら全根で届く。七内点の弧では二つの次数配置だけ保留した。
- **分岐点と削除点数。** [複数の分岐点を残してサボテンを縮めた場合](lean/edge-loss/BranchingCactus.md)も、分岐点が一つの最小被覆に含まれ、縮約後に全ての分岐点で次数三以上となる全域木があれば任意の根で成り立つ。[森にするための最少削除点数](lean/edge-loss/Feedback.md)が $a$ なら一般の連結盤で $31d\le6n-1+62a$。
- **独立集合とクリーク。** [独立集合外の各点に二隣点ずつ割り当てられる場合](lean/edge-loss/StarCover.md)には $d/n<7/39$。[クリークの代表と残りの単独の点が独立で、代表を取り除いても連結な場合](lean/edge-loss/CliqueLinks.md)は $5d\le n$、[等号は五点だけ](lean/edge-loss/CliqueRigidity.md)。[代表を固定しないクリークを介した結合](lean/edge-loss/ClusterStars.md)にも上界が延びた。
- **ブロックごとの次数制限。** [根と隣点で二通りに切る方法](lean/edge-loss/BlockDegree.md)で、各ブロック内の次数が三以下なら $3d\le n$、指定穴でも $3(\alpha-F_x)\le n+5$。切断点の全次数に制限はない。[頂点を加える順序](lean/edge-loss/BlockCharge.md)で、同一成分に既に四つ以上の隣点を持つ挿入の最多回数を $b$ とすれば、一般にも両式の右辺に $2b$ を足せばよい。超過 $d$ には上記の一般上界が使える。指定穴の式の補正を外せるかが残る。
- **初期穴を指定する場合。** [両端に葉を付けた道](lean/edge-loss/FixedHole.md)では、穴を指定すると三駒減る。二点から九点までの全連結盤の有限検査では $6(\alpha-F_h)\le4(n-\alpha)+6$ と $3(\alpha-F_h)\le n+1$。最小の三駒差は八点で、二式の等号を同時に達成する。[穴を除くと二点以上の成分が二つ以上残る場合](lean/edge-loss/CuttingHole.md)は $6(\alpha-F_h)\le4(n-\alpha)+4$ で、4 は最良。三つ以上なら $3(\alpha-F_h)\le n$。[初期穴が葉で、その葉と隣点を除くと非連結](lean/edge-loss/AdjacentCut.md)でも $3(\alpha-F_h)\le n$。隣点より先にある成分に初期穴からも辺が出る場合には条件が残る。

### 等号と指数の係数

- **サボテンの等号。** [五点の節を二分木に沿って並べる](lean/edge-loss/BinarySquares.md)と $n\equiv5\pmod{10}$、[四本の腕を使う](lean/edge-loss/EvenSquares.md)と $n=50,60,70,\ldots$ で $5d=n$ となる。[サボテンの等号の位数](lean/edge-loss/CactusOrder.md)はこれで尽きる。[閉路数の上限を決めた最大超過](lean/edge-loss/CactusParity.md)も決定した。等号の最小閉路数は奇数 $d$ で $(d+1)/2$、偶数 $d\ge10$ で $d/2+3$。[五十点では根付き同型を除き一つ](lean/edge-loss/CactusUnique.md)。閉路数をちょうど $a$ に指定した場合も [$2a<n\le5a$](lean/edge-loss/CactusDense.md) と [$n>5a$](lean/edge-loss/CactusExact.md) に分け全て決定した。等号の最大閉路数は奇数 $d$ で $d$、偶数 $d\ge10$ で $d-2$。最小から最大までの整数を全て取れる。例えば五十点で十閉路以下なら最大十、ちょうど十閉路なら九。
- **規則の再検査と追加辺。** [四閉路の再検査](lean/edge-loss/audit_square_rules.py)では六点の跳躍から二入力の規則 13,331 件を再生成し、単一の欄を持つ表の組 11,552 件で出力も照合した。葉以外で二分岐以上を許し[任意に辺を追加](lean/edge-loss/SquareExtensions.md)しても指定した根で上界が成り立ち、[等号を保つ追加辺](lean/edge-loss/SquareEquality.md)は内部節ごとに分類できる。[各節が四角形を含み独立数の和が保たれれば](lean/edge-loss/SquareFactor.md)、節間の辺と根の位置を任意にしても等号を分類できる。全ての連結盤を対象とする[十五点までの有限検査](lean/edge-loss/FifteenAll.md)では等号は五点の一例と十五点の二例。
- **手順を制限したときの反例。** 深さ優先木を固定して手に使う辺を限定すると[七点で失敗する](lean/edge-loss/FixedDFS.md)。[終点を二部の片側に制限](lean/edge-loss/ColorCost.md)すると、完全マッチングのある木で色を選べても最悪 $\Theta(\varphi^n)$ 手を要する。[ある最大独立集合に含まれればよい場合](lean/edge-loss/Extendible.md)は九点の木で五分の一を超え、[最悪の超過の漸近係数は $1/4$](lean/edge-loss/ExtendibleSpider.md)となる。
- **係数。** [二本の枝](lean/edge-loss/BinaryFans.md)により $k\ge2$ で $-\log_\varphi\Theta_k$ の上界を偶数なら $5k-1$、奇数なら $5k+2-\log_\varphi 2$ とできる。[木を混ぜる](lean/edge-loss/MixedFans.md)と奇数で $5k$、[五十点の枝](lean/edge-loss/EvenFans.md)を使うと奇数 $k\ge11$ でも $5k-1$ に改善できる。小成分の最適解を無制限の頭部へ延ばせない。
- **頭部が木の場合。** [木の構成](lean/edge-loss/BlockCost.md)と[木の手数超過の最適値](lean/edge-loss/TreeOptimal.md)から $\gamma_{\rm tree}=31/6$。$n$ 点の木での最大値は $\lfloor(6n-1)/31\rfloor$ なので、$5d=n-1$ に達する位数は $1,6,11,16,21,26$ に限る。[木の下界の再検査](lean/edge-loss/audit_tree_lower.py)では葉も子も区別し、跳躍の射影から手を再生成して 28 件、延べ 1,081,675 状態、408,326 終点条件を確認した。
- **削除点数と閉路数。** [最少削除点数と損失幅の比を指定した極限](lean/edge-loss/FeedbackSlope.md)は二成分の混合で記述できる。[全域部分グラフとの比較](lean/edge-loss/SpanningPrice.md)で最大費用を達成する頭部の最少削除点数を $\lceil(k-54)/62\rceil$ 以上とし、削除点数の上限 $a$ が固定なら $D_{k,a}=31k/6+O_a(1)$ を得た。[サボテンで閉路数を $\beta$ とした鋭い上界](lean/edge-loss/CactusRank.md)は $31d\le6n+2\beta-1$。頭部をサボテンに限り閉路上限と幅の比が $b$ に近付くと、係数は $\max\{5,31/6-b/3\}$。[根から必要な点数だけ切り出す](lean/edge-loss/CactusPrice.md)と、上限 $a$ の全てで指数を $\max\{5k,(31k-2a)/6\}+O(1)$ とできる。

### 損失の起きる盤と辺の数

- **[二本腕型でない不足盤の数](lean/edge-loss/SecondShape.md)。** そのほぼ全てを七点の三本腕と道で説明した。損失盤では、一本を消してこの条件を満たす場合が一つでもあれば数える。[検査器](lean/edge-loss/check_second_shape.cpp)は十二点の根付き木 4,766 個の 34,821 目標と追加辺 747 件を調べた。[位相による指数の範囲](lean/edge-loss/EdgeLoss/SecondShape.lean)は Lean で検証した。[さらに二形の外](lean/edge-loss/ThirdShape.md)の割合は低点を次数 $d$ 以下とすると、固定した $0<\eta\le1/4$ と $4\le d<n^{1-\eta}$ で二進対数が $-n+\log_2\binom nd+O_\eta((\log n)^2)$ である。閾値の移動を 3,512 件、低次数の一点を付ける構成を 20 件調べた。[二形の外の個数の相対式](lean/edge-loss/ThirdRelative.md)では $x=\log_2n,\ x^{2+\eta}\le D\le n^{1-\eta},\ d=\lceil D\rceil-1$ として、不足盤の相対誤差は $O_\eta(x^2/d+dx^2/n)$。高点に接する場所まで問うとき、入口の一つ前に低点が付く項が加わる。$D=n^{3/4}$ で二項の比が任意の正の定数に近づく列を構成した。[追試](lean/edge-loss/check_third_relative.py)で遠端 45,056 件と 66 例 4,896 手を検査した。[二項分布の尾と通常項を別々に数値計算](lean/edge-loss/check_third_transition.py)し、遷移の中央で追加項の割合は $p=28$ の 0.5016690 から $p=50$ の 0.5000122 になった。主項の比較であり盤数の直接計数ではない。小さい閾値の相対誤差が残る。
- **[二種類の削除がある損失盤](lean/edge-loss/MixedShape.md)。** 二本腕と三本腕の両方に戻れる個数は、三本腕の不足盤数の同型を除けば一倍、標識付きでは三倍に指数的な相対精度で一致する。ほぼ全てで損失辺は四閉路上の二本に限る。[検査](lean/edge-loss/check_mixed_shape.py)では低点の辺の交換 58,178 通りと十五点の盤の延べ 536,435 局面を調べた。[四閉路の補正](lean/edge-loss/SquareTerm.md)により、通常の閾値では上の主項が過大で、その差は二点少ない全不足盤数（標識付きならさらに $n(n-1)$ 倍）に指数的な相対精度で一致する。位相が整数境界から離れれば損失辺三本と四本の場合を分けて数えられる。[十八点の三例](lean/edge-loss/SquareExamples.md)は二点を除いた場合と合わせ、延べ 24,639,203 局面で確認した。小さい固定閾値での同じ補正と整数境界の扱いが残る。訂正として、第4節での引用を指数的な例外だけを除く範囲に限った。長い道の除外は必要な精度に届かない。その長さでも二つの整数判定は一致し、結論は変わらない。
- **[二つ目の振動](lean/edge-loss/SecondWave.md)。** $p=\lceil\log_\varphi(n\sqrt5)\rceil$ が偶数で位相が整数境界から離れているとき、損失盤数と不達盤数の比を加法誤差 $O((\log n)^6/n)$ で求めた。黄金比による位相の極限を固定しても、遠端の独立数を整数に丸める影響が残る。対数の二乗で割った補正の集積点全体は、位相によって閉区間または一点。偶数の $p$ ごとに一つ整数を選ぶときの端点付近の密度も求めた。[奇数長の四つの範囲](lean/edge-loss/OddWave.md)では、二つの入口の補正も引く。[臨界位相](lean/edge-loss/OddWindow.md)では実数の集積点全体が $(-\infty,-5(\log_\varphi2)^2/8]$ となる。次数を固定した後の検査を 194,387 件、二つの入口を交換した順序付きの集計を 6,068,412 件照合した。[分散の別証明](lean/edge-loss/CountVariance.md)では、辺のビットを読むのが両端の二点だけであることから次数の条件を満たす点数の分散と選択後の平均のずれを抑えた。[Lean](lean/edge-loss/EdgeLoss/CountVariance.lean) で有限評価を検証した。[境目を片側から見る](lean/edge-loss/OddSide.md)と、$H_2(h)=1/2,\ 0<h<1/2$ を満たす $h$ の周囲では、集積区間が開く速さの先頭係数は $\sqrt{h(1-h)/2}$ になる。同稿の $u$ を用い、$(u-h)\sqrt{x/\ln x}$ の極限に課した条件である。整数境界付近での同じ尺度の評価が残る。
- **[二つ目の振動と確率論の既報](lean/edge-loss/PriorWave.md)。** 独立数の集中の中心と、独立な各ビットが二因子に効く場合の積評価・集中不等式を既報と照合した。選択後の平均のずれの二乗を点数と相対エントロピーの積で抑える。[Lean](lean/edge-loss/EdgeLoss/SelectEntropy.lean) では公平ビットの有限平均で、指数関数の評価、平均 1 の密度による重み付け、事象による条件付けを検証した。係数が最良である例は手計算である。

[黄金比の次の振動の英語稿](output/pdf/oscillation.pdf)に全形を合わせる上下界の証明を収録した。辺の選択で盤を重ねて数えず削除の前後で連結性を課す。近道で目標に届くための大きさの仮定を明示し、[小さい遠端の検査](lean/edge-loss/check_fork.py)では三角形で一駒足りない四例を個別に確認した。[別実装の検査](research-round-25/solitaire/README.md)では、12 点の目標付き根付き木 34,382 組を検査した後で 16,888 型を得た。

[損失辺の本数の英語稿](output/pdf/loss-counts.pdf)に全位相の分布と二本の確率の訂正をまとめた。[前向きの全手検査](research-round-25/solitaire/forward_even.cpp)でも 19 点の盤で二本を確認し、[近似式の計算](research-round-25/solitaire/loss_law.py)を十進の直接和と照合した。さらに[必須点の次数のずれ](lean/edge-loss/MarkedShift.md)を求めた。偶数長の内点で、二本の個数を不達盤数で割った比の誤差が $O((\log n)^4/n)$ となり、次数の境目での次の項が見える。[二項分布の評価](lean/edge-loss/EdgeLoss/MarkedShift.lean)は Lean で検証した。

### 訂正と影響範囲

[共通隣点の小盤の訂正](lean/edge-loss/CommonTarget.md)。九点で追加辺を入れた後にも共通隣点が孤立するとした説明を直した。36 盤中、次数零は 4 盤。十点と十一点も含めて全 9,258 盤で最大独立集合に必須であることと指定したマッチングを検査した。半分下界に影響はない。さらに[局所手の投影](lean/edge-loss/audit_gap_moves.cpp)を三点の手から再構成し、通常点の 24 条件で 36,934 記録を照合した。

[被覆数の差による下界](lean/edge-loss/BeyondCover.md)の根での加点の重複を訂正した。枝の一組を戻す場合を再検査して定理を維持した。

### 検算の範囲と残る問い

検算は各リンク先にコマンド、検査範囲と期待値を付した。[EdgeLoss](lean/edge-loss/README.md) では 137 モジュール全ての再生、依存公理の出力 248 件の照合、木の 51,637 証明書と 810,518 手の検証を終えた。Lean で検証した範囲には[最大値公式の算術部分](lean/edge-loss/EdgeLoss/CactusRank.lean)や[長さの分割](lean/edge-loss/StretchCover.md)がある。核の列挙や個々の手順の合法性は別のプログラムで確認した。証明と検査には AI を使用した。有限表を含む全体の形式化、人による独立査読、新規性の確定は未了。

半分予想で差二を解決するまでの手順も残す。まず[被覆側の二対を一辺でつなげる場合](lean/edge-loss/AdjacentGaps.md)を扱った。[橋だけの道で離れ、内点の次数が二の場合](lean/edge-loss/BridgeGaps.md)も、内点が $k$ 個なら $2F\ge\alpha+\max\{0,\lfloor k/2\rfloor-4\}$。[共通隣点を四点削除後の最小被覆に含められる場合](lean/edge-loss/CommonCover.md)には、枝分かれや弦も許せる。[その点が必須の場合](lean/edge-loss/CommonTarget.md)も解けた。[二対の距離が三なら](lean/edge-loss/ThreeGaps.md)中央の辺をマッチングに使えるかで分ける。

道の内点間にマッチング辺がないとき、[被覆される内点が二点続く場合](lean/edge-loss/Transverse.md)に続き、[未被覆点が交互に現れる場合](lean/edge-loss/Alternate.md)も解けた。[最短路上で内部のマッチング辺を最大にする](lean/edge-loss/InternalGaps.md)と二対の距離が六以下なら半分を残せる。さらに道上の被覆点を最大にして未被覆点が残る場合も距離を問わない。さらに[反例ならどこで切っても両側の手順がつながらないこと](lean/edge-loss/AllTwoGaps.md)を四段階の帰納に使い、差が二の全例で半分下界を得た。

差三で三対を結ぶ分岐のうち、[一点が三対に隣接](lean/edge-loss/ThreePairHub.md)する場合も解けた。次は中心から各対までの距離が違うときに、腕の一つを先に切ってほかの二本の指定先を保てるかを調べる。

## 2026-12-25　第24巡　問題13　全単閉路グラフでの $5d(A,x)\le |A|$ の解決と等号分類・二閉路の境界

[前巡で残った閉路長六以上の閉路外根](lean/edge-loss/UnicyclicCost.md)を含め、閉路をちょうど一つ持つ任意の有限単純連結グラフ $A$（$|V|=|E|=n\ge3$）と任意の指定点 $x\in V(A)$ に対して $5d(A,x)\le |A|$ を証明し、等号達成例の完全分類と二閉路（$\beta_1=2$）での新たな等号例を得た。

- **一般証明（[木の一成分](lean/edge-loss/TreeCost.md)の 270 表 $\mathcal{T}_{270}$ を基盤とする有限反鎖閉包）**：
  1. **全単閉路グラフでの上界（[証明](lean/edge-loss/UnicyclicAll.md)・[C++20 検査](lean/edge-loss/check_unicyclic_all.cpp)・[Python 小盤・証書検査](lean/edge-loss/check_unicyclic_small.py)）**：長い閉路弧を先に $\mathcal{T}_{270}$ へ畳み込む二つの全域木切断——根に接しない $v_1 v_2$ を切って $v_1$ を空終局に制限する切断と、根に接する $v_0 v_{\ell-1}$ を切って閉路辺上の高々二回の内部跳躍で外部語を変えずに隣接を解消する切断——を同一盤上で欄ごとに最大化し、任意の閉路長 $\ell\ge3$ と任意の茎長 $r\ge0$ で $5d(A,x)\le |A|$（3,912 表、基底 `11,569,822` 組、茎 `1,056,240` 対）、閉路上の根（$r=0$）では常に $5d(A,x)\le |A|-1$（`77,760` 対）を示した。
  2. **単閉路の完全等号分類と巡回八組の拡張（[証明](lean/edge-loss/UnicyclicSharp.md)・[C++20 検査](lean/edge-loss/check_unicyclic_sharp.cpp)・[別実装監査](lean/edge-loss/audit_unicyclic.cpp)）**：五点の[四角形の枝](lean/edge-loss/SquareFan.md)を除く全ての単閉路盤で $5d(A,x)\le |A|-1$（3,505 表、基底 `11,626,676` 組、茎 `946,350` 対）を示した。同時に[十二点までの八通りの巡回組の局所補題](lean/edge-loss/SmallFans.md)を任意の点数の木（$n\ge2$）と五点四角形以外の全単閉路盤へ拡張した（同稿第2・3節の頭部極限は深さ・点数の有界性も別途使うため区別する）。
- **二閉路・三閉路での新たな等号例と有限検査**：
  - 茎 `0-1(葉2)-3-4` の先に五点の四角形の枝を二本付けた十五点の二閉路盤（$|E|=16,\ \alpha=9,\ m=9,\ d=3$）および弦 `(2,4)` を加えた三閉路盤（$|E|=17$）で $5d(A,0)=15=|A|$ かつ巡回八組の最大値 $0$ を達成することを全 $2^{15}$ 状態の 0–1 最短路で確認した。単閉路での五点四角形の唯一性と巡回八組の厳密不等式に対して $\beta_1\le1$ は鋭い境界である。
  - [独立監査器](lean/edge-loss/audit_unicyclic.cpp)で $3\le n\le14$ の全 `657,196` 個の根付き単閉路グラフを枝刈りなしの 0–1 最短路で全数検査し、別途 $n=15$（枝刈りなし `1,335,269` 個）および $16\le n\le19$（合法手ロールアウト上界枝刈り付き、$3\le n\le19$ 計 `164,436,536` 個）でも定理と一致することを確認した。
- **検証の境界と次の一手**：AI による手証明・有限閉包計算・2系統独立実装照合であり、Lean 形式化、人による査読、先行研究の優先権確認は未了。次は $\beta_1\ge2$（特に複数の四角形の枝が茎を共有する二閉路以上の連結成分）でも $5d(A,x)\le |A|$ が成り立ち[極限係数](lean/edge-loss/Slope.md) $\gamma=5$ が確定するか、あるいは $5d(A,x)>|A|$ の反例が現れるかを調べる。

## 2026-12-25　第23巡　問題13　単閉路グラフでの $5d(A,x)\le |A|$ の証明範囲と構造障壁

第22巡の[次の問い](RESEARCH_PRIORITIES.md)のうち、[一成分の手数条件](lean/edge-loss/Slope.md) $5d(A,x)\le |A|$ を閉路がただ一つの連結グラフ（単閉路グラフ、$n=|A|\ge 3$）で調べた。[木の一成分](lean/edge-loss/TreeCost.md)の 270 プロファイル $\mathcal T_{270}$ を土台にした 2-port 閉包と独立再実装の C++20 検査により、次の範囲を確定した（[解説・証明手順・残る障壁](lean/edge-loss/UnicyclicCost.md)）。

- **一般証明（[木の一成分](lean/edge-loss/TreeCost.md)の $\mathcal T_{270}$ 被覆補題を前提）**：
  1. **閉路上の根（Case I）全域**：$x\in V(C)$ なら全ての閉路長 $k\ge 3$ で $5d(A,x)\le |A|$、さらに $\deg_A(x)\ge 3$ または $k\ge 5$ なら $5d(A,x)\le |A|-1$（72段で 7,087 状態に収束）。
  2. **短い閉路 $k\in\{3,4,5\}$ 全域**：$x\notin V(C)$ も含め、$k=3$ では常に $5d(A,x)\le |A|-2$（剪定なし 35段・578プロファイル）、$k\in\{4,5\}$ では常に $5d(A,x)\le |A|$（厳密順序付き 4-tier 閉包）。
- **無限族の定理**：`covers(T_270, p_empL(H))` を満たす背骨（$k\ge 3$）、$c_0$ の両隣が $\mathcal B_4=\{239,250,264,265\}$ に入る盤（$k\ge 4$）、$C_4$ や $n_0\le 8$ 核・$C_5,C_7\dots C_{12}$ 上に任意の木を付けた盤（$(A_5,x_{\text{leaf}})$ を除く）で $5d(A,x)\le |A|-1$。
- **有限検査と明示証人**：`lean/edge-loss/check_unicyclic_witnesses.cpp` で $3\le n\le 13$ 全単閉路グラフ（`21,871` 盤）の $(A_5,x_{\text{leaf}})$ 以外の $5d\le |A|-1$ と、$5d-n=-1$ となる明示列（$n=11,16,21,26,31$、最大 $2^{31}$ 厳密最短路）を確認した。別探索コードでは $3\le n\le 17$（`1,363,817` 盤）や $n_0\le 14$ 核（`92,265` 個）、$C_6\dots C_{10}$ 多枝盤（`12,220` 個）にも反例はない。
- **再現・検証結果**：`lean/edge-loss/` で `check_unicyclic_cost.cpp` と `check_unicyclic_witnesses.cpp` を `-std=c++20 -O3 -Wall -Wextra -Werror -pedantic` で実行して全 `assert` を通過し、公開用検査 `python3.12 -B scripts/check_publication.py` も通過。Lean 4.37.0-rc1 の単閉路部分の形式化、人間の査読、新規性の確認は未了。
- **次の一手**：未証明で残ったのは **$k\ge 6,\ x\notin V(C)$ かつ $p_{\mathrm{empL}}$ が $\mathcal T_{270}$ 未覆で $\mathcal B_4$ の制約も外れる場合** のみ。1-port 記憶 `p_empL` は裸の弧 `0^m` 上で 2 頂点あたり `-3` ずつ降下して有限長 $H_{85}$ で全欠損へ落ちることを特定したため、次は双方向 `(p_empL, p_empR)` 追跡、長い `0^m` 弧上の 2 文字以下制限語、または $A-e$ 上の対向辺課金で残部を閉じる。

## 2026-12-25　第22巡　問題13　一辺を消したときの指数と初期穴の下界

前回の公開時点は `1dcd0d3`。引き続き二頂点以上の有限単純連結盤を扱い、辺削除では削除後も連結とする。個数は指定しない限り同型を除く。$\mathrm{ED}_k(n)$ は、一辺を消して最大終局駒数 $F$ を $k$ 以上減らせる $n$ 点の盤数。該当辺が何本あっても盤を一回ずつ数える。

**最初に読む成果。** [二駒の指数](lean/edge-loss/Save6.md)は一駒からの差が 6、[三駒](lean/edge-loss/Seventeen.md)は 11 となった。二駒で予想を確認した直後に、同じ差で増える予想を十七点の木が破った。幅をさらに増やすと、[一成分の手数で決まる定数](lean/edge-loss/Slope.md) $\gamma\in[5/2,5]$ が現れる。[下限は後に 3 に改善した](lean/edge-loss/ForkThird.md)。特に[二変数の定理](lean/edge-loss/Joint.md)は $k\to\infty,\ k=o(n)$ なら
$$
 \log_2\bigl(\mathrm{ED}_k(n)/\mathrm{ED}_1(n)\bigr)
                      =-(\gamma+o(1))kn
$$
を与える。固定した $k$ での誤差を流用せず、取り除いた層と残った成分の両方を評価した。

### 追試と訂正の順序

| 記録 | どこを確かめるか |
|---|---|
| `2f0d135`、`29dea73`、`31a8798`、`2fa2cd7` | [全域木と最大独立集合の同時選択](lean/edge-loss/Save6.md)と[二種類の典型形](lean/edge-loss/Rigidity2.md)。木にない辺が目標交換を妨げる。深さの総和の最小性を使い、別実装で交換と合法手を再生した。 |
| `532e2ca`、`be8c349` | **前巡の訂正。** [十九点の反例](lean/edge-loss/EvenPair.md)では偶数長でも遠端への入口が二本とも損失を生む。旧 `0e80015` の二本ちょうどの確率と分散の該当部分は使わず、[必須点を含めた式と適用する位相](lean/edge-loss/ForcedPair.md)を使う。一駒全体の振動の指数は変わらない。 |
| `ad50a9d`、`ff5ffbe`、`6a54ee0` | [一点挿入](lean/edge-loss/Inserted2.md)から[二駒損失辺を二本以上持つ盤の係数](lean/edge-loss/PairCases.md)へ。主項は $\mathrm{ED}_2(n-1)/2$、[標識付きの場合](lean/edge-loss/PairMoments.md)にはさらに $n$ が掛かる。 |
| `3404261`、`66f7692`、`11371cf` | [三駒の上界](lean/edge-loss/Save11.md)と十七点の木を照合する。[二つの分岐点](lean/edge-loss/TwoCentres.md)を使うと、全ての固定 $k\ge3$ で指数差 $6(k-1)$ を棄却できる。 |
| `77d8040`、`7b2b700`、`bdf1c79`、`6332547`、`43b3f93` | [固定幅での不足と損失の対応](lean/edge-loss/AllK.md)、[有限頭部への帰着](lean/edge-loss/HeadBound.md)、[振動が消える条件](lean/edge-loss/AllExponent.md)、[相対近似](lean/edge-loss/AllRelative.md)。有限計算への帰着と各幅での数値の決定を区別する。 |
| `c24f4ad`、`ad962cc`、`118556c`、`ca2068a` | [四角形の枝](lean/edge-loss/SquareFan.md)が[各成分十二点まで](lean/edge-loss/SmallFans.md)では十分大きい幅で最良。成分制限を外すと、[層の初期重みを加える比較](lean/edge-loss/Slope.md)が利く。 |
| `e7726ab`、`92da85c` | [一辺を消して増える駒数](lean/edge-loss/Reverse.md)は九点以上で最大二駒。該当する盤の頻度については、[頭部の最適化](lean/edge-loss/ReverseCut.md)を有限個の候補に帰着した。 |
| `9522ff0`、`0edb3fe`、`2c15b18`、`f45f623` | 原問の半分下界 $2F\ge\alpha$ は全二部盤を含め、最小頂点被覆数と最大マッチング数の差が[零](lean/edge-loss/KonigHalf.md)か[一](lean/edge-loss/OneGap.md)なら成立する。[独立検査](lean/edge-loss/AuditOneGap.md)の範囲を確認する。 |
| `20e422e`、`add8c32` | [どの初期穴からでも独立数の三分の一](lean/edge-loss/PairThird.md)。五点の木で最良。[英語稿](output/pdf/fixed-hole.pdf)では小分類も手で証明した。[原稿から手順を読む検算](research-round-22/solitaire/README.md)と全手探索の両方がある。 |

### 検証の境界と再開点

[Lean の検証手順](lean/edge-loss/README.md)で全121モジュールを再生し、主要170件の依存公理を照合した。`38868db` の[木の手順の再生](lean/edge-loss/TreeReplay.md)、`bbd6d09` の[密な部分での指定集合への到達](lean/edge-loss/DenseTarget.md)、層の漸化式と上下からの収束を含む。個数の定理全体や半分下界全体の形式化は未了。[自動検証](.github/workflows/verify.yml)の主要手順はローカルで確認した。GitHub 上の Linux 実行結果は未確認。第21巡の `scripts/check_review.py` は16件通過した。これは第22巡の検算件数ではない。

[原典の調査](lean/edge-loss/PriorSolitaire.md)では類似の到達問題や線グラフ上の結果を分けた。研究と検算は AI による。人の査読と優先権の確認は残る。第22巡で独立に読める英語稿にしたのは指定穴の下界である。黄金比の漸近理論と損失辺数分布の続編は各証明を整理してから原稿にする。

**次の問い。** $\gamma=5$ と同値な $5d(A,x)\le |A|$ を閉路のある一成分で調べる。頭部の規模を広げる前に、[木の手数](lean/edge-loss/TreeCost.md)で使う操作の組と、付け足した辺で終局の独立性が失われる条件を照合する。原問では被覆数とマッチング数の差が二つの場合を優先する。指定穴で三分の一になる一般盤の分類、辺削除で二駒増える盤の個数の上界、木に限った極限定数の改善には検討中の候補がある。再検証と公開版への統合が済むまで本記録の確定結果には含めない。

## 2026-12-25　問題13　黄金比の次の振動から、個数と損失辺の本数分布まで

**最も重視する結果**は、一駒以上を失う連結盤の[全ての形での振動](lean/edge-loss/Oscillation.md)と、これを[個数の相対誤差と本数分布の全変動距離がともに $O(n^{-1/2})$ となる式](lean/edge-loss/AllPhases.md)まで強めたことである。削除後も連結な場合を扱う。ほぼ全ての損失盤で該当する辺は一本だが、本数の分散は $n/(8\log_\varphi n)$ に漸近する列を持つ。近道の位置と、遠端で独立数まで届くための費用を、一つの数え上げから読み取れることに価値がある。

### 追試の順序と失敗からの変更

| 主な記録 | 次に確認できること |
|---|---|
| `019386e`、`c3cefed`、`f612af0`、`b75ea04`、`3b47844` | 二ハブの例だけでは盤数を指数的に過小評価する。[五点の道](lean/edge-loss/Fork.md)から出発し、[必須点の同時削除の反例](lean/edge-loss/Forced.md)を避けて[全域木を選ぶ証明](lean/edge-loss/LeafTree.md)と[低次数部の決定](lean/edge-loss/Rigidity.md)に進む。 |
| `f46945d`、`9c939c7`、`d7351ad`、`18c64b0`、`bcfbdf9` | [整数境界](lean/edge-loss/Boundary.md)では二通りの長さが競う。遠端の独立数を一つに固定せず、[最小交差数との同時分布](lean/edge-loss/Relative.md)を使う。追加後も届かない盤に同じ形の定理を再適用した。 |
| `d83528b`、`4e1421d`、`24e0f46`、`0e80015` | 接続数を小さく固定しても独立数が一増える項に負ける。[三本以上の確率](lean/edge-loss/Peaks.md)、[分散](lean/edge-loss/Flux.md)、[正規分布の境目](lean/edge-loss/Critical.md)、[内部の弦の分類](lean/edge-loss/Chord.md)の順に読む。最後の旧版は[入口の見落とし](lean/edge-loss/EvenPair.md)を訂正した。 |
| `9fd048a`、`5a963c7`、`fbfdd23`、`2936726`、`578a813` | [損失が二駒以上の割合](lean/edge-loss/Save4.md)は $2^{-4n+o(n)}$ 以下。[六倍の木](lean/edge-loss/Six.md)から $2^{-6n+o(n)}$ 以上。[発散する損失](lean/edge-loss/Sublinear.md)には別に一様な評価がある。 |
| `5e3f6b1`、`3800007`、`7b101eb`、`c2f4dba` | 原問では[全連結盤の下界](lean/edge-loss/General.md)、[直径四の既報の訂正](lean/edge-loss/DiameterFour.md)、[被覆数三の分類](lean/edge-loss/Three.md)、[二部グラフでの線形の改善](lean/edge-loss/Linear.md)を得た。一般の半分予想は残る。 |

### 正しさと新規性

[検証手順](lean/edge-loss/README.md)で警告をエラー扱いにしてビルドし、主要103件の依存公理と全97モジュールの再生結果をソースと照合した。第21巡の有限検査16件も再実行した。今回の最終確認では木の手順の二つの C++ 検査器でそれぞれ 4,766 本、34,821 目標が一致した。一般の漸近評価、有限検査から全域への接続、森による準備や二部の手順には手証明を含む。具体的な実行方法と期待値は各稿にある。

AI による研究・再検証である。先行研究と照合した範囲は[分野別評価](review/trees.md)と各稿に記した。初出と人による専門査読は未確認。既知の確率不等式、既報の木の厳密値と、その応用や訂正を区別する。

### 次に確かめること

二駒の条件付き頻度の指数で 4 と 6 の差を閉じたい。[十二点以下の頭部](lean/edge-loss/Head12.md)では下界の形を超えない。次は一駒の省略後も二つの補給費用を同時に抑えられない十三点以上の枝を分類し、全域木の外の辺が目標の交換を阻む場合を切り分ける。形式化では、根付き木の有限検査の出力から合法手順を Lean 内で再検査できるようにすることが優先である。

## 2026-12-25　問題13　大きな損失の頻度と、道の先端に届く条件

[研究評価](review/trees.md)では、最も強い進展を[条件付き頻度の両側評価](lean/edge-loss/Next.md)と判断した。損失が一駒でも生じうる非同型盤で、最悪の辺を選んだ場合を数える。十分大きい n で、63 駒から最大損失まで、k 駒以上失う割合は一様に $2^{-\Theta(kn)}$。一割（端数切り捨て）を失う場合、指数は n の二乗の規模になる。[Lean の定理](lean/edge-loss/EdgeLoss/FullTail.lean)では削除の前後とも連結。

### 方針を選んだ理由と対応するコミット

| 記録 | 判断の根拠 |
|---|---|
| `5df085f` | 道を一歩短くした差を見るには同型を除く際の誤差が大きかった。近傍の多重集合と階乗を残し、奇数長の道で遠端の最適手順の初手を転用した。 |
| `0bdbfa8` | 接続先を一点に固定すると、選べたはずの辺をほぼ n 本失う。遠端の終局に使わない点への接続を許し、剰余の下界を 1 改善した。 |
| `21bc275` | 固定 k ごとの評価では k を増やす際に n の下限が変わる。二つの偶奇をまとめ、構成を一様化した。 |
| `56329b3` | 初期穴の位置によって最初に必ず失う重みが異なる。これを区別し、二つの切り上げを同時に比較して 63 駒の上界を得た。 |
| `a084e60` | [先端への到達](lean/edge-loss/Delivery.md)では、単調な非負の頂点重みを全て使っても十二頂点で判定が破れる。使える駒の組をマッチングで数え、分数頂点被覆とのずれを特定した。 |
| `0b1eb7b` | 下界を得た盤が実際にどれだけ失うかを確認するため、削除後にも駒を残す手順を構成した。指定辺での二値の評価を得た。道なしの [9k+3 頂点の構成](research-round-15/geometry/handoff-13.md)には以前から手証明がある。 |
| `b4bb2f6` | 到達を防ぐための空白が広すぎると費用がかかる。[跳び返し](lean/edge-loss/EdgeLoss/Parry.lean)なら一層の空白で足りる。 |
| `5796de5` | 大きな k では低次数点の多さを使い、最大損失まで対数の規模を決めた。指数の係数と 63 の最適性は不明。 |

[一括検証](lean/edge-loss/README.md)は `16c3e00` で統合。Lean 4.37.0-rc1 と固定版 Mathlib で全74モジュールの警告なしビルドと LeanChecker の再生が成功した。[主要51件の依存公理](lean/edge-loss/axioms.log)は標準の三つだけ。`python3.12 -B scripts/check_review.py` は16件全て成功した。先端への到達の有限検査を含む。AI による検証で、人による査読と優先権の確認は残る。

**次の一手**　[指定辺の損失を二値に絞った結果](lean/edge-loss/EdgeLoss/Tight.lean)で、片側三本・遠端が完全グラフの場合を分ける。[固定 k の剰余の収束](RESEARCH_PRIORITIES.md)、ワークショップの原問の一般連結盤での半分下界は未解決。初版の PDF・HTML はこの続編を含まない。

## 2026-12-25　問題13　黄金比と一辺の削除の形式証明

[第21巡の原稿](research-round-21/solitaire/README.md)の定理1・2を[Lean 4.37.0-rc1 と Mathlib で証明](lean/edge-loss/README.md)した。削除前後が連結な場合を扱う。

- [頻度](lean/edge-loss/EdgeLoss/Main.lean)は全同型類と連結同型類の両方を分母として証明。[最大損失](lean/edge-loss/EdgeLoss/Maximum.lean)は頂点数に比例する。
- [典型形](lean/edge-loss/EdgeLoss/Shape.lean)は、損失が正の全ての辺が対象。道の長さと外れる点数に許す定数を調整すれば、任意の固定した $c>0$ に対し、十分大きい $n$ で条件を外れる割合を $2^{-cn}$ 以下にできる。
- 当時確認した6件の依存公理は標準の3公理のみ（[現在の記録](lean/edge-loss/axioms.log)の先頭6件）。全33モジュールを警告なしでビルドし、LeanChecker で再生した。既存の有限検査15件も再実行した。初版 PDF・HTML の検証状況は形式化の前のもの。
- **再開点**　[次の課題](RESEARCH_PRIORITIES.md)は対数の線形誤差の収束。非連結の場合の形式化、全連結盤での半分下界、人による査読、優先権の確認は残る。

## 2026-12-25　第21巡　全16問の再評価と三つの集中研究

[全体評価・出典・訂正・掲載条件](RESEARCH_REVIEW.md)に問題10、Open Math OS、集中研究を含めた。[評価基準](QUALITY.md)の S は、独立して発表する数学的価値についての編集判断。原問の完答、人による査読、優先権の認定とは区別する。

- **13・日本語版**　辺削除の定理と証明を[図を操作できるHTML](output/html/edge-loss-ja.html)と[PDF](output/pdf/edge-loss-ja.pdf)に収録。手数と重みに黄金比が現れる箇所はそれぞれ4ページと7ページ。
- **13**　[辺削除による損失の頻度と典型形](research-round-21/solitaire/README.md)に黄金比が現れる。固定した損失幅に対する対数の主項を証明。原問でも[一頂点を削除すると森になる場合](review/apex.md)まで下界を拡張し、[全木の旧稿](sprint-p13/proof_edge_sum_trees.md)の違法手を修正した。
- **01**　[倍加の逆への反例](research-round-21/simplicial/README.md)は最小4頂点、連結なら5頂点。全ての山が正の六山でも二つの無限族を得た。[奇数総数の必要十分条件](review/games.md)は19以上。
- **14**　[良い辺ラベルの最大辺数](research-round-21/labeling/gossip.md)は既知の上界 $U$ から $3\sqrt n$ 以内で、$2U$ が整数なら床に達する。13頂点の別検算と切断補題の訂正は[評価稿](review/labeling.md)に記した。
- **再開点**　[第21巡の検算](scripts/check_review.py)を `python3.12 -B scripts/check_review.py` で再生。次は[問題13の道の長さと補給量](RESEARCH_PRIORITIES.md)を優先する。

## 2026-12-24　第20巡　15問の検証

問題01〜09・11〜16を1巡した。各問の検証範囲、証明、実行手順と再開点は[第20巡の一覧](research-round-20/README.md)にまとめた。

- **等級B（14）**　良い辺ラベルを持つ60頂点の単純グラフの最大辺数は **174または175**。Mehrabian–Mitsche–Prałat の定理1の整数上界177を175に下げた。同論文の貪欲な計数も176辺を許す。一般に $n=2^{2m}-2^{m-1}$、$m\ge3$ では $f(n)\le mn-2^{m-1}-1$。次は175辺の可否と先行上界の追加照合。[証明・検算](research-round-20/geometry/bound14.md)・[公表定理](https://arxiv.org/pdf/1211.2641#page=2)
- **問題15**　公表21点から15点を残し、旧座標以外に加えた9点に共線な4点がなく、共線な三つ組が高々6組なら、左右差2以下の決定直線がある。前巡で残った接続数4と5を排除。全54,264組と回転18,102代表の二実装で検査した。次は三新点証人が7本以上で豊かな軸を含む場合。[範囲・証拠](research-round-20/geometry/six15.md)
- **等級A**　原典の問いの全範囲に新たに答えた成果は0件。04では初期値から純周期となる全三手減算規則で、条件 (a) と逆 mex の違反位置を対応させた。[証明と既報の範囲](research-round-20/nim/pass.md)
- **原稿候補**　14のほか、03で同時勝利手の共通の境界11を証明。05で通常平方と同時に避けられる shuffle square の半長の閾値を12,000から437へ下げた。13では次数和の条件で細分盤の厳密値を求め、16では断面の射影から新たな必要条件を得た。[03](research-round-20/games/handoff-03.md)・[05](research-round-20/words/shuffle.md)・[13](research-round-20/geometry/degree13.md)・[16](research-round-20/geometry/area16.md)

## 2026-12-21　第19巡　15問の検証

問題01〜09・11〜16を一巡した。各問の証明、再現手順、次に調べる条件を[第19巡の一覧](research-round-19/README.md)にまとめた。

- **等級B（14）**　良い辺ラベルを許す単純グラフの最大辺数について、Mehrabian–Mitsche–Prałat の公表上界から得られる整数値を、30頂点で **73から72**、62頂点で **184から183** に改善した。同論文の貪欲な計数が排除できない辺数を、通話履歴を順逆両方から組み合わせて排除した。一般に $k\ge5$ なら $f(2^k-2)\le k2^{k-1}-k-3$。30頂点では71辺の構成まであり、$71$ と $72$ のどちらが最大かは未決。[証明・比較・検算](research-round-19/geometry/handoff-14.md)・[公表上界](https://arxiv.org/pdf/1211.2641#page=2)
- **等級A**　今回は原典の問いの全範囲に新たな Yes/No を与えた成果は0件。問題04では、最小手1と中間手が最小手の2倍の場合に、初期値から到達する周期が予想1の条件 (a) を満たすことを示した。Fable が見つけた到達しない周期の反例を独立に検証して無限族に拡張した。[証明と Lean の局所補題](research-round-19/pass/README.md)
- **Hexagon Math投稿候補**　07は同じ文字数構成の長さ $p$ のブロック列の任意の因子で $n/2-2p^2-2p$ の下界を証明した。08は Dekking 固定点の符号長8以下の全均一二進像に、任意に大きい周期のアーベル立方が現れることを示した。03・14・16を含め、再現と先行研究比較を明記した原稿候補を保存した。[証明・再現と残る検証](research-round-19/README.md)

Open Math OS は今回の定期実行でも Codex 内ブラウザを開けなかった。Fable の相談結果は初期値と周期の両方を計算して照合した。[相談記録](research-round-19/consultation/README.md)

## 2026-12-14　第18巡　15問の検証

問題01〜09・11〜16を一巡した。各問の証明・実行ログ・次の一手は[第18巡の一覧](research-round-18/README.md)に記録した。直前の[第17巡の証明と Lean 検証](research-round-17/README.md)を引き継いだ。

- **等級Aの再検証（04）**　Larsson–Manabe–Miyadera の予想1の全山高版は **No**。既報の否定解に加えて、最大手について最小の反例 $\{2,4,7\}$ と、$\{1,4,5k\}$ ($k\ge2$) の無限反例族を確認した。予想2は **Yes**。加法型の零の配置に対する短い別証明を Lean で検証した。両予想の Yes/No は公表済み。予想1を初期値から到達する周期部のみに限った場合の逆方向は引き続き調べる。[原典と証拠の照合](research-round-18/pass/README.md)・[既報](https://hexagonmath.org/2612.01257v1)
- **等級B（14）**　31頂点の良い辺ラベル付きグラフの辺数上界を **76から75** に下げ、既知の75辺構成に一致させた。元の上界は Mehrabian–Mitsche–Prałat の定理1の整数値で、同論文の貪欲評価も76を排除しない。同条件での強化を逆順も含むサイズ多重集合から証明し、二つの列挙と合法な増加道を独立に再生した。31頂点の先行優先権は照合を続ける。[1ページの証明](research-round-18/geometry/handoff-14.md)・[公表上界](https://arxiv.org/pdf/1211.2641#page=2)
- **投稿候補**　03の指定勝利手の密度、08の短い均一符号に対する Dekking 固定点の障害、09の辺を共有しない概素数円、14の31頂点の厳密値、16の正四面体展開図の頂点制約をまとめた。特に08では、符号長6以下の全均一二進符号に対して、像に任意に大きい周期のアーベル立方が現れる。16では、頂点対和の差の一つが非零周期になることから、有理座標の単純多角形を除外した。[候補と残る検証](research-round-18/README.md)

Fable から得た予想2の方針を数学的に検証した。Open Math OS は今回の定期実行では Codex 内ブラウザに接続できなかった。[相談と再開点](research-round-18/consultation/README.md)

## 2026-12-14　第17巡　4問の研究草稿と形式検証

問題03・07・09・13の[研究草稿と検算](research-round-17/README.md)をまとめた。[Lean で検証した範囲](lean/round17/README.md)には、問題03の固定二山が6以下の全28行の分類と、問題13の一回細分グラフの終局に関する定理が含まれる。問題07・09では主定理の一部の補題を形式化した。

## 2026-12-09〜10　第16巡　問題02・04・14・15

問題02では、四山 Gale Nim を判定する有限機械の下界を、以前の計算値2,718,472から **102,425,721状態** に更新した。頭を $(2,b)$、$b\le67$ とし、共通する54個の高位語を使って、同じ機械状態ではありえない接頭辞を区別した。[周期と状態の区別](research-round-16/gale/odd-periods.md)・[可変幅の検査](research-round-16/gale/affine-periods.md)

また、頭 (3,4) の全必敗局面を分類した。残る二山がともに5以上のとき、例外4組の後は $m=14+4k$ に対する $(m,m+3),(m+1,m+2)$ となる。四山が相異なり全て2を超える原問A8の一断面である。頭 (2,5) も分類し、0〜7の全64対で残り二山の高さを無制限にした勝敗表を Lean で確認した。頭 (6,7) で入力の1の個数が3の倍数かを判定する還元も、ゲームの合法手から Lean で確認した。[証明・全行の検査](research-round-16/gale/README.md)

問題15では、公表21点のうち**少なくとも16点を残す任意の24点配置**に、左右の開半平面の点数差が2以下の決定直線があることを示した。共有数が16・17・18の場合は最適値が2、19・20・21の場合は1である。上界は新点の実座標と共線性を制限せず、下界は全決定直線を検算した有理数配置で達成する。従って差3以上を全直線に要求するには、公表点を少なくとも6点除く必要がある。[16点での全20,349削除と8新点](research-round-16/geometry/sixteen.md)・[共有数別の証明と達成例](research-round-16/geometry/README.md)・[19点の独立検査](research-round-16/geometry/audit-sharp-nineteen.md)

共有15点では、新9点に4点共線がなく、共線な三つ組が高々5組なら上界2を示した。7個以上の新点が共線の場合にも上界2となり、9個が全て共線なら最大値は1である。残る共有15点の入射型が次の対象になる。[15点の進捗と再開位置](research-round-16/geometry/README.md)・[5組までの分岐の検査](research-round-16/geometry/fifteen-three-triples15.md)

また公表21点を全て残して21〜27点を置くと、決定直線の最小差の最大値は全点数が奇数なら2、偶数なら1である。追加点が全て同じ直線上なら、この式を任意の追加点数で示した。旧点を担当する線の位置と、交点に置く新点の順位を二つの独立な双対掃引で調べた。下界は1本の直線の両端に点を足す入れ子の配置で達成する。[21〜27点の全配置](research-round-16/geometry/all-original26.md)・[任意個の共線追加](research-round-16/geometry/collinear-all-sizes.md)・[一般の両端拡張定理](research-round-16/geometry/median-extension.md)

公表点を何個残すかも自由にした場合、旧点と同一実直線上の追加点を合わせた全点数が2・4なら最適値0、3〜19の奇数または6以上の偶数なら1、21以上の奇数なら2である。旧点の699,135軌道と軸の位置を検査し、中央順位を通る1,790件を別実装でも全て排除した。共線性を制限しない28点では、公表21点を含んで差2を達成する集合は非自明なユークリッド対称性を持てない。[全点数の完全な表](research-round-16/geometry/collinear-subsets.md)・[独立した検査](research-round-16/geometry/audit-collinear-subsets.md)・[28点の条件](research-round-16/geometry/all-original28-symmetry.md)

問題04では、最小山27を固定した局面で、入力の1の個数の15による剰余を判定できる。長さ4の桁ブロックによる還元を実際の勝敗から Lean で証明した。Smolensky の下界により、任意の素数 $p$ について定数深さ・多項式サイズの $\mathrm{AC}^0[p]$ 回路では必敗判定ができない。最小山37で MOD225 を判定する1局面還元も、全38行のゲームから Lean で証明した。[最終定理](research-round-16/pass/circuits/GameCounting225.lean) 最小山の上限が8以下なら $\mathrm{AC}^0$ に入り、9〜26なら MOD$_5$ 相当となる。[構成・有限範囲の分類](research-round-16/pass/circuits/README.md)・[ゲームからの最終証明](research-round-16/pass/circuits/GameCounting.lean)

固定山の有限集合を指定し、入力桁・その否定・定数を直接配線して一定個の勝敗判定を組み合わせるとき、判定できる法は各固定行の最小最終周期の奇数部の最小公倍数の約数にちょうど一致する。それ以外の法では入力長に比例する個数の非適応的問合せが必要十分である。[線形下界](research-round-16/pass/circuits/linear-queries.md)行9で MOD5 を判定するには、5入力までは一問、6入力からはちょうど二問が必要である。行35で MOD9・45 は一問が必要十分である。固定山1の問合せに限れば、$n$ 入力の奇偶に必要な回数はちょうど $\lceil n/3\rceil$ となる。[三入力の構成と適応的な下界](research-round-16/pass/circuits/row-one-finite.md)行37の一局面に MOD225 を60桁26入力で配線する構成は全入力長で Lean 検証済み。60桁をまたいで配線すると、1800桁795入力が厳密な最適密度を初めて達成し、60桁の全ての倍数で最大入力数を決定できる。1,800桁の最適構成もゲームの合法手に接続してLeanで確認した。[最適構成の形式証明](research-round-16/pass/circuits/OptimalCounting225.lean)[法の分類](research-round-16/pass/circuits/literal-spectrum.md)・[独立した検証](research-round-16/pass/circuits/audit-bounded-projections.md)・[行37の配線](research-round-16/pass/circuits/joint-packing225.md)・[全周期数の最適値](research-round-16/pass/circuits/packing-attainment225.md)・[6入力での二問の下界](research-round-16/pass/circuits/six-input-row9.md)

問題04の一山減算族 $a\{1,2n,2n+1\}$ では、予想3(a)の二つの等式が同時に成り立ち続ける最小の山高を、全ての正の $a,n$ で決定した。終局でのパス規約により $a(K+1)$ または $aK+1$ となり、$K$ は $n=1$ なら4、$n=2$ なら19、$n\ge3$ なら $6n+4$。どちらも閾値直前で反例がある。[定理と検証](research-round-16/subtraction/README.md)

問題14では、Klein の12月3日公開の論文が10頂点16辺の例によりMehrabianらの問いに否定解を与えたことを確認した。[Klein の論文](https://arxiv.org/abs/2612.04841)

良い辺ラベル付けをもつグラフの最大辺数 $f(n)$ について、$K=\lfloor\log_2n\rfloor$、$U(n)=n(K-1+n/2^K)/2$ とすると、**$2U(n)$ が整数の全頂点数で $f(n)=\lfloor U(n)\rfloor$** と示した。全ての $n$ でも $0\le U(n)-f(n)\le12\sqrt n$ で、2の連続する冪の間で端から相対的に離れた範囲では誤差が対数の二乗以下となる。上界は通常の単純道に対する定義から Lean でも確認した。また $f(13)=22, f(14)=25$ を確定した。[一般の評価](research-round-16/graphs/balanced-gossip.md)・[半整数の構成](research-round-16/graphs/half-integral-gossip.md)・[中間範囲](research-round-16/graphs/interior-gossip.md)・[13・14頂点](research-round-16/graphs/thirteen.md)

さらに $k\ge4$ の全てで $f(2^k+2)=k(2^k+2)/2$ を得た。小さい場合に $f(17)=33, f(18)=36, f(21)=44, f(23)=50, f(27)=62$ を確定した。[中央の通話を使う証明](research-round-16/graphs/central-call.md)・[整数の人数分布と四つの極値](research-round-16/graphs/size-extrema.md)

9頂点14辺の3候補のいずれにも良い辺ラベル付けが存在しないことを、ラベルの相等も許してLeanで証明した。nautyによる全118同型類の照合と合わせ、第15巡の $f(9)=13$ の上界を別検証した。[証明と列挙](research-round-16/graphs/README.md)

問題04では、パス付き三山 Nim の149,423状態下界を Lean で形式検証した。2,048×2,048表の全座標でパス有無の再帰を確認し、14,270件の証書を最終定理に結合した。さらに9桁の接頭辞で366,129状態を得た。4,096平方の全表と証書をつなぎ、**2,216,447状態**をゲームの合法手から Lean で証明した。[最終定理](research-round-16/pass/widearms/State2216447.lean)・[公理の確認](research-round-16/pass/short10/state-kernel.log) また固定山の必敗補完の周期を77行で確定し、一様な有限機械があれば周期は山に比例する共通倍数を割ることを示した。32,768平方の勝敗表と固定山76までの周期を組み合わせ、**144,252,265状態**を区別できた。別実装で全代表を合法手から再生した。[1億状態の計算と検算](research-round-16/pass/expanded/README.md)・[固定山の結果](research-round-16/pass/fixed-rows/README.md)・[366,129状態の証明](research-round-16/pass/short9/README.md)・[定理・再現手順](research-round-16/pass/README.md)・[検証ログ](research-round-16/pass/149423-kernel.log)

## 2026-12-07　問題07の中央の欠陥を含む全位置で下界を証明

第15巡で残った中央の高々5か所を解決した。$m\ge4$ 個の1ランの一つを $b$ から $b+1$ に伸ばした語族では、任意の欠陥位置、反復数、正のラン長で、相異なるアーベル平方因子が $\lfloor n/4\rfloor+1$ 個以上ある。内部の欠陥では、そのランをまたぐ $b$ 種類と、偶数長の1ランを囲む $a$ 種類を、従来の周期部分と単色平方に追加する。端の欠陥は従来の個数式を直接評価できる。証人を65,664組で照合し、個数不等式と欠陥を分けた前後半の等式をLeanでも検証した。これで候補07-2が成立する。全二進語に対する予想1は引き続き研究対象である。[全位置の証明・再現手順](research-round-15/words/central-defect.md)・[原典の予想1](https://arxiv.org/html/2604.23188v1#S1)

## 2026-12-07　第15巡

問題01〜09・11〜16の15問で、新しい検査または証明を行った。等級Aでは、問題04の関連文献に明記された減算Nimの予想3に対する第13巡の反例候補を再検証し、**記載の量化では No** と確認した。等級Bは問題05の第2固定点で、排除したFIFO幅を公表値30、前巡34以下から **35以下** に更新した。投稿候補には04の終局規約と閾値の修正、07の7ランの個数式と欠陥位置の定理、15の点配置の置換に対する部分定理を記録した。[04の1ページ](research-round-15/pass/handoff.md)・[05の証書と査読](research-round-15/words/README.md)・[第15巡の再現資料](research-round-15/README.md)

| 問題 | 第15巡の結果と適用範囲 | 次の一手 |
|---|---|---|
| 01 Circular Nim | 三つの固定山断面で、実際の勝敗の対角方向の最小最終周期が64。第2山の上限12まで圧縮して照合。[証拠](research-round-15/games/README.md) | 周期が64になる最初の断面の特徴と、その先の倍増を調べる |
| 02 四山Gale | 頭 (2,4) について第12巡の式を全整数で証明。尾は小さい6対、または c≥18、c≡2,3 (mod 4)、d=c+2。最大山116の別計算では該当6,441局面で一致。[無限範囲の証明](research-round-15/gale/README.md) | Brouwer・Guyの分類との関係を確かめてから頭 (2,5) へ進む |
| 03 Global Fibonacci Nim | (5,b) の 5≤b≤1,024 で必敗補完を全て求め、c≤6b を照合した。最大は b=839 のとき5,034。[独立計算](research-round-15/games/README.md) | この行に対する一様な上界の構造を調べる |
| 04 パス付きNim | **等級A相当。** Larssonほかの一山減算Nimの予想3、§4.2の式(36)を各族で反証。a=1の反例は終局規約の差に依存しない。n≥3でも減算不能時にパス不可なら反例がある。奇数減算の二族では二つの規約ごとに最小の一様閾値を証明した。[原典照合・Lean・証明](research-round-15/pass/README.md) | 偶数減算を含む族 (a) の閾値を、規約を固定した上で全パラメータについて確認する |
| 05 Shuffle square | **等級B（第2固定点）**。同じ置換長37の語の全非空因子でFIFO幅35以下を排除。幅の公表値30、前巡の検証済み幅34。全702,645,321状態を検査。[証書](research-round-15/words/35b-check.log) | 第1固定点の幅34で資源を節約する閉包計算を検討する |
| 06 アーベル平方回避 | Keränenの4文字を三元語へ写す一様長1〜10の文字置換の全探索で障害を得た。長さ4は4符号の43,046,721通りを別実装でも検査。[範囲と再現](research-round-15/words/README.md) | 隣接対を文脈に使う変長の符号を別に調べる |
| 07 平方因子数 | 左右非対称の7ランで中央が偶数長の場合のアーベル平方数を厳密に決定。より長い周期語の1ランだけを1文字増やす問題では、中央高々5か所以外で普通の平方による下界を証明。[7ランの式](research-round-15/words/even-ends.md)・[欠陥位置の定理](research-round-15/words/off-center.md) | 中央の欠陥をまたぐ因子の重複を制御する |
| 08 アーベル立方 | 保存した長さ3,749の語で、任意位置の0〜12文字を1文字長いブロックに置き換える全編集を排除。証人の立方をなす1ブロックの長さは最大281。[検査範囲](research-round-15/words/README.md) | 13文字以上の変更か、複数箇所の変更を調べる |
| 09 Sunの素数円 | 偶数18〜400の素数辺二部グラフで、任意の辺を含む2因子と含まない2因子がそれぞれ存在することを確認。[全辺決定](research-round-15/games/README.md) | 2因子を単一の円へ合成できる十分条件を得る |
| 11 Stanley数列 | 端点による差の下界を全16≤k≤32,768で比較し、16分割で D_k/H_{2k}≥29/185 を確認。[有限範囲の証明書](research-round-15/games/README.md) | 同じ基準で大きいkを扱い、端点評価の一般式を検討する |
| 12 Van Eck数列 | 文字別の出現対を時間帯に分けると既存42件を全て認証。別に200万超〜500万の接頭辞で3倍期限も確認。[二つの試行](research-round-15/games/README.md) | 有限区間認証を、時期を仮定しない出現条件へつなぐ |
| 13 Fool’s Solitaire | 二側の枝数 p,q が非対称でも、辺削除後の木の厳密値は L+⌊(5−p−q)/3⌋。差kを9k+3頂点で実現する構成を得た。[拡張と再生](research-round-15/geometry/README.md) | 削除前の値も一般の非対称条件で決める |
| 14 Good edge-labeling | 橋なし・最短閉路長5以上の平面グラフで、次数と面の分布からマッチング・カットを保証する不等式を得た。[構成・範囲](research-round-15/geometry/README.md) | マッチング・カットの全称命題に必要な面の構造を絞る |
| 15 平衡直線 | 公表21点から任意の3点を除いて6実点を追加する場合、**新6点に共線3点がなければ**差2以下の決定直線が必ずある。全1,330削除組から入射条件を調べ、旧線テストを通る唯一の候補にも差0の直線があった。5点以上共線の場合も排除した。[部分定理](research-round-15/geometry/README.md) | 新3点または4点が共線となる配置を分類する |
| 16 Refolding | 上帽子の4回転像が面を埋める水平移動を固定モデル内で全実数について分類。1/84単位で84を法として0と32の二つ。[敷詰め検算](research-round-15/geometry/README.md) | 帽子の変更を許した場合に移動と貼合せがどう変わるか調べる |

Fableは公開問題04の奇数減算族の証明を点検した。Open Math OSはこの定期実行でCodex内ブラウザに接続できず、前巡の問題13査読の状態を取得できなかった。[外部照合](research-round-15/consultation/README.md)

## 2026-12-05　第15巡　15問の検証・Lean 4カーネル証明と独立査読

> 統合時の注記（2026-12-05）。この巡は別ブランチで「第12巡」として記録していた。main に同名で別内容の第12巡（12月2日の補助命題45件）があるため、第15巡に改番した。問題13の「単一辺最大降下量の非有界性」は、下の「2026-12-02　問題13：辺の削除は fool's solitaire 数をいくらでも下げる」の節で既に解決済みで、ここでの減少幅2の族はその特殊な例にあたる。

問題01〜09・11〜16の15問すべてについて新たに検証可能な一歩を完了した（問題10は対象外）。難所の証明検証・修復には Open Math OS（`2026-math-workshop`、Kimi K3.1 Pro Ultramath）を用い（問題03・16でいずれも `PROVED #2`）、主要7候補の論理・既報性・3行導出可能性の独立査読には Fable（Claude CLI）を併用した。また問題01・02・04・07・14の5問で `sorry`・`native_decide` 不使用（標準公理のみ）の **Lean 4 カーネル証明** を完成させた。[第15巡の再現一覧とLean証明](research-round-15/README.md)

**有望候補（独立査読と再現証拠による客観整理）。**
- **問題14（B+・A候補に最も近い）**：Mehrabian–Mitsche–Prałat（SIAM J. Discrete Math. 2013, arXiv:1211.2641）§3 の “in fact $f(n)=b(n)$?” について、$f(10)\ge 16>15=b(10)$ と新発見の $f(11)\ge 18>17=b(11)$ の単調増加歩道一意性を Lean 4 カーネル証明した。さらに $1\le n\le 8$ では MMP 上界 $\lfloor(n/2)\log_2 n\rfloor$ と $b(n)$ が一致し、$n=9$ では $\{C_3,K_{2,3}\}$-free な (9v, 14e) グラフが代数的に $\Delta=4$ に限られ独立2実装（C++・Python）でちょうど3同型類、全3個が長さ5以下の閉路のみで BAD（非巡回向き探索木 193/314/459 節）となるため $f(9)=13=b(9)$、すなわち **$n=10$ が厳密最小反例次数** であることを確定した（残課題：Mehrabian 単著・学位論文を含む MMP 全被引用の網羅確認、$n=9$ 列挙の `nauty geng -t` 照合および UNSAT 証明の DRAT/Lean 化）。[Lean証明](research-round-15/lean/Problem14_GoodEdgeLabeling.lean) ・ [C++検算](research-round-15/graphs_geo/p14_n9_exact.cpp) ・ [Python検算](research-round-15/graphs_geo/p14_n9_and_f11_verify.py)
- **問題01（B+）**：Ehrenborg–Steingrímsson (1996) Q9.1（倍加定理の逆）／Horrocks (2010) Q29 に対する6頂点8辺グラフ反例（$2\mathbf{1}\in P \land \mathbf{1}\notin P$）を `Fin 6 → Nat` 上で Lean 4 カーネル証明した（到達可能局面は $2\mathbf{1}$ 以下の729局面）。さらに全単純グラフ（**連結・非連結とも**）で $\{0,1\}^n$ 上の全探索を実施し、$n\le 5$（全52同型類、$n=5$ は $\{0,1,2\}^5$ 上も0）・$n=6,m\le 7$（全78同型類）に反例はなく、$n=6,m=8$（全24同型類：連結22・非連結2）中にちょうど2個（いずれも連結・唯一違反 `111111`）と最小性を確定した（1次元グラフ複体・$\{0,1\}^n$ 局面の範囲）。[Lean証明](research-round-15/lean/Problem01_DoublingConverse.lean) ・ [全探索検証](research-round-15/games/p01_minimality_all6.py)
- **問題13（B）**：Loeb–Wise (2015) の $K_{2,b}+e=K_2\vee\overline{K_b}$ では単一辺削除降下量 `DROP=1` が既知定理の組合せで出る一方、新3変数無限族 $G_{p,q,r}=T_{p,q,r}+(1,2)$（$p,q,r\ge 2, n=p+q+r+4$；$T_{p,q,r}$ は Beeler–Walvoort 2015 型の直径4木）では $\alpha$ 不変のまま $F(G)=\alpha$（2跳躍終局）・$F(T)=\alpha-2$（二部木4跳躍下界＋4跳躍終局）となり、**Loeb–Wise join 族外で単一辺削除 `DROP=2`** を達成することを証明・検算した（副産物として $ED(n)\ge\lfloor(n-8)^2/4\rfloor$；残課題：Beeler–Walvoort 系での $F(T_{p,q,r})$ 既報照合と単一辺最大降下量の非有界性）。[検算](research-round-15/graphs_geo/p13_drop2_verify.py)
- **正誤補遺候補（問題03・04・07）**：03は Larsson & Rubinstein-Salzedo（`arXiv:1509.08527`, IJGT 2018）Theorem 19 の証明欠陥を修復する6族同時帰納証明を Open Math OS（`PROVED #2`）で完了・ローカルDP検算（Lean 形式化は未実施）。04は Larsson–Manabe–Miyadera（`arXiv:2605.14321v1`）Conjecture 3(b)/(iii) の統一族 $S=\{a,(2n+1)a,(2n+2d+1)a\}$ の閉形式とパスなし再帰成立の必要十分条件を Lean 4 証明（$h$ が与えられれば数行；直接PDF本文での 3(iii) $n$ 域再照合は残課題）。07は Fazekas ら Theorem 8(b) の3-`a`最小化語分類を全 $n\ge 4$ で完全訂正し、$n\ge 8$ を Lean 4 証明。

| 問題 | 第15巡の検証済み結果と原問との関係 | 証拠・再現 | 残る穴・次の一手 |
|---|---|---|---|
| 01 | ES Q9.1 逆／Horrocks Q29 の6頂点8辺反例を Lean 4 カーネル証明。連結・非連結含む全単純グラフの $\{0,1\}^n$ 探索で $n\le 5$・$n=6,m\le 7$ は0件、$n=6,m=8$ で厳密に2個（いずれも連結）と最小性を確定（原問の脇の問いへの否定的解答）。 | [Lean](research-round-15/lean/Problem01_DoublingConverse.lean) ・ [py](research-round-15/games/p01_minimality_all6.py) ・ [log](research-round-15/games/p01_minimality_all6.log) | 高次元単体複体や一般山サイズ $\{0,1,2\}^6$ での最小性確認、および ES/Horrocks 後続引用の再照合 |
| 02 | 3山 Gale's Nim（1山以下で終局）の2補題 $G(1,b,c)=b\oplus c$・$G(a,a,c)=c\ (a,c\ge 2)$ を Lean 4 証明し、$a,b,c\le 35$ の直接 mex と第4巡 `RowArray31.lean` 1,396項目で100%一致（構造補題であり単独の新規成果ではない）。 | [Lean](research-round-15/lean/Problem02_Gale3Grundy.lean) ・ [py](research-round-15/games/p02_cross_check_row31.py) ・ [log](research-round-15/games/p02_cross_check_row31.log) | 既存の第10巡4山タイル群（残120重タイル）の分割 Lean 化と並行し、3山 $a=2$ の shifted-XOR 閉形式を解析 |
| 03 | Larsson & Rubinstein-Salzedo (`arXiv:1509.08527`) Theorem 19 の証明欠陥（`BB-3`/`BB-4`・`(3,3,5;2)`族外遷移・証明中の `(0,1,2;6)\in N`）を修復する6族同時帰納証明 `{E_1,E_2,E_3,K,V,U,B,D}` を Open Math OS（`03-global-fibonacci-nim-udk8`, `PROVED #2`）で完了。独立DP（$n\le 150, r\ge 2$, 8,304状態, 0誤り）と Zeckendorf 分割（$c\le 20{,}000$）をローカル検算。 | [py](research-round-15/games/p03_verify_6family_dp.py) ・ [log](research-round-15/games/p03_verify_6family_dp.log) | OS 出力の6族帰納証明テキスト本体は未 Lean 化（DP は命題検査のみ）。6族帰納の Lean 4 形式化 |
| 04 | Larsson–Manabe–Miyadera (`arXiv:2605.14321v1`) 予想3(b)/(iii) の統一族 $S=\{a,(2n+1)a,(2n+2d+1)a\}$ の閉形式と、全 $x\ge(2n+2d+2)a$ でパスなし再帰成立 $\iff \neg(n=d\land \lfloor x/a\rfloor=4d+2)$ を Lean 4 証明（全96組で独立検証）。3(b)は $n=1, x\in[6a,7a-1]$、3(iii)は $n=2, x\in[10a,11a-1]$ のみ破綻。 | [Lean](research-round-15/lean/Problem04_LMMConj3Unified.lean) ・ [py](research-round-15/games/p04_verify_lmm3_unified.py) ・ [log](research-round-15/games/p04_verify_lmm3_unified.log) | 原典PDF本文での 3(iii) 量化域（$n$ の下限）と 3(a) 式(35) の直接照合；第10巡183万状態 DFA 下界資産は別系統で保持 |
| 05 | 第11巡定理 D05（$k=4$ の十分長い shuffle square 回避）に対し、浮動小数点・`exp`/`log` 不使用の純有理数 Weierstrass-LLL 証明で明示閾値 **$N(4)=46$**（$c=1/20, \theta=451/500, q=4353/5000$）を確定。あわせて $|S_3(n)|=3,15,93,621,4425\ (n=1..5)$ 厳密計数と $k=3$ 半長 $\ge 2,3$ の長さ60回避プローブを確認。 | [py](research-round-15/words/p05_rational_lll_N46.py) ・ [log](research-round-15/words/p05_rational_lll_N46.log) | $k=3$ で十分長い shuffle square 回避無限語が存在するか（He–Post 5.3 付近の成長率上界）；第10巡の $\varphi_2$ 幅34証書は確定資産として維持 |
| 06 | Keränen 85文字種語（84辺・12対）上の長さ2 Parikh 符号のうち、ブロック整列 period$\ge 2$ アーベル平方を避けるものは $S_3$ 対称を除き**7個**のみで、全112語順すべてが種語上の奇数オフセット切断で破綻する障害を確定。また Rao 未決3値集合 $\{0,1,2\}, \{0,1,3\}$ 双方で長さ600の加法的立方回避語を検証。 | [py](research-round-15/words/p06_keranen_parikh_obstruction.py) ・ [log](research-round-15/words/p06_keranen_parikh_obstruction.log) | Keränen 符号枠組を離れ、$\{0,1,2\}$ または $\{0,1,3\}$ 上の加法的立方回避を与える直接モルフィズム（Cassaigne/Rao 型）の構成 |
| 07 | (a) `a` を3個含む二進語の最小化。長さ6・7で定理8(b) の列挙から漏れた語は[同論文の表2](https://arxiv.org/pdf/2604.23188#page=4)に既載。$n\ge 8$ で非連続配置を排除するための下界式の算術を Lean で検証。語の因子数と下界式をつなぐ部分は形式化の対象外。(b) Fici–Saarela (2014) Conj 4 を $n=5..19$ 全探索で反例0確認。 | [Lean](research-round-15/lean/Problem07_ThreeAMinimizers.lean) ・ [py](research-round-15/words/p07_3a_verify.py) ・ [cpp](research-round-15/words/p07_asm19.cpp) ・ [log](research-round-15/words/p07_asm19.log) | 5変数7ラン下界の Lean 4 化（`omega` 256分岐回避の代数分解）および一般7ラン証明；Conj 4 の理論的証明 |
| 08 | Dekking 遷移行列の厳密スペクトル（$\lambda_1=2+\rho\approx 3.3247$, $\lvert\lambda_{2,3}\rvert=\sqrt{4-2\rho+\rho^{-1}}\approx 1.4510>1$ の非 Pisot 性）と1段持上げの厳密ずれ法則 $\Delta L'=\alpha e$, $\Delta\pi'=\alpha(d^2-de+e^2)$（$(d,e)\ne(0,0)$ ではずれの符号は $\alpha$ と同じ） を証明し、第10巡の `(8,3)`, `(1,-7)` 第9→10反復実データと一致確認。 | [py](research-round-15/words/p08_dekking_spectral_drift.py) ・ [log](research-round-15/words/p08_dekking_spectral_drift.log) | Dekking 固定点上の半径発散（定半径無限持上げの非存在）を厳密閉鎖してこの路線を打ち切るか、別モルフィズムへ移行するかの判断 |
| 09 | Sun (`arXiv:1309.1679v9`) Conjecture 3.9 の全偶数 $n\ge 6$ に対し、$n\ge 10$ で高々5種の隣接和のみを使う初等閉形式構成を与え、全2,498件（$n\in[6,5000]$ 偶数）で検算（ProofXiv に OEIS A228886 の検証済み証明が既載のため新規性は主張しない）。 | [py](research-round-15/nt/p09_sun39_even_5sum.py) ・ [log](research-round-15/nt/p09_sun39_even_5sum.log) | Sun Conjecture 3.9 の奇数 $n$（$n\equiv 1,3\pmod 4$ の既報確認含む）または未解決本体（素数円）の構造的十分条件 |
| 11 | 全 $N\in[3,36]$ の 3-AP-free modular set を完全列挙（計170個：$N=3,9,10,27..34$ のみ、$11..26$ は16連続で0）。全170個が $\lvert A\rvert\in\{2,4,8\}$ かつ $N\ge s_m$ を満たし、Moy–Rolnick Conj 7.1 の $N<s_m$ 反例は $N\le 36$ に不在（$N\le 15$ は独立 Python で全件一致）。 | [cpp](research-round-15/nt/p11_modular_n36.cpp) ・ [log](research-round-15/nt/p11_modular_n36.log) ・ [py](research-round-15/nt/p11_py_crosscheck.py) | $N\ge 37$ への探索拡張（$|A|\ge 10$ の 3-AP-free 極値帯）と、$N\in[11,26]$ 不在を説明する $r_3(N)$ 上界の解析的定式化 |
| 12 | OEIS A352641（mod $n$ Van Eck）を $n\le 300$・最大2,500万ステップまで検証し、$n=1,3,4$ 以外の全297個が定数1へ収束することを確認。$n=1,3,4$ の状態の前周期／状態周期／出力周期／循環節（法1の出力は初項から0で、出力の最小前周期は0）。$n\le 30$ を独立 Python 実装で再検算。 | [cpp](research-round-15/nt/p12_a352641_n300.cpp) ・ [log](research-round-15/nt/p12_a352641_n300.log) ・ [py](research-round-15/nt/p12_cycles_py.py) | なぜ $n\ge 5$ で定数1（全剰余が連続2回出現する到達）へ落ちるかの遷移グラフ構造解析 |
| 13 | Loeb–Wise (2015) の $K_{2,b}+e$ は `DROP=1` で既知定理組合せと照合。新3変数無限族 $G_{p,q,r}=T_{p,q,r}+(1,2)$（$p,q,r\ge 2$）で $\alpha$ 不変のまま単一辺削除 **`DROP=2`** を証明・検算（$n\le 14$ 全探索＋125組検証；副産物 $ED(n)\ge\lfloor(n-8)^2/4\rfloor$）。 | [py](research-round-15/graphs_geo/p13_drop2_verify.py) ・ [log](research-round-15/graphs_geo/p13_drop2_verify.log) | Beeler–Walvoort (2015) 直径4木での $F(T_{p,q,r})$ 既報照合、および BR §5(i) 単一辺削除降下量 $F(G)-F(G-e)$ の非有界性 |
| 14 | $f(10)\ge 16>b(10)$ と新発見 $f(11)\ge 18>b(11)$ を Lean 4 カーネル証明。$1\le n\le 8$ の $f(n)=b(n)$ と、独立2実装（C++・Python）による $n=9$ 全 $\{C_3,K_{2,3}\}$-free (9v,14e) 3グラフの BAD 証明により $f(9)=13=b(9)$、**$n=10$ の最小反例次数を確定**。 | [Lean](research-round-15/lean/Problem14_GoodEdgeLabeling.lean) ・ [cpp](research-round-15/graphs_geo/p14_n9_exact.cpp) ・ [py](research-round-15/graphs_geo/p14_n9_and_f11_verify.py) | MMP (2013) の全被引用（Mehrabian 単著・学位論文含む）の網羅確認、$n=9$ の `nauty geng -t` 照合・DRAT/Lean 化 |
| 15 | 21点 `min_imbalance=2` 配置の24共線式の厳密 $\mathbb{Q}$-ヤコビアン階数24を確認し、全18本の豊富直線（長さ5が3本、長さ3が15本、すべて imbalance 2）のどれか1本を任意の1点の微小法線摂動で崩すと、**18/18 すべてで直ちに `min_imbalance<=1` へ低下**する局所剛性障害を確認。 | [py](research-round-15/graphs_geo/p15_rigidity_18lines.py) ・ [log](research-round-15/graphs_geo/p15_rigidity_18lines.log) | 21点配置の局所摂動路線はこの剛性確認をもって打ち切り、別構成または既存123点構成の文献照合のみへ切替え |
| 16 | 第11巡で撤回された凸単純多角形 DCT 共通展開の不存在証明を、Open Math OS（`16-akiyama-demaine-korman-s6wb`, `PROVED #2`, 独立査読3件 `no gap found`）で Lemma 12/13/15 非依存の等辺凸六角形帰着として完全決着。中心三角形角度恒等式を乱択1,000例でローカル検算。書誌訂正：原典は Arseneva–Demaine–Kamata–Uehara (CCCG 2022)。Demaine–Kamata (`arXiv:2612.05415v1` §7, OS照合報告) に一般結果があるため新規性は主張しない。 | [py](research-round-15/graphs_geo/p16_hexagon_verify.py) ・ [log](research-round-15/graphs_geo/p16_hexagon_verify.log) | 本題（立方体と正四面体の一般 refolding）への新規アプローチ検討（凸多角形版は既報含め完了扱い） |

## 2026-12-05　問題13の辺削除族で減少幅を厳密化

第13巡のグラフ族で、辺 $ab$ を消したときの減少幅は $\lceil(2m-2)/3\rceil$ と証明した。各枝に葉が2枚以上あれば、枚数は不揃いでもよい。跳躍で増えない重みと左右の合同条件から上界を出し、3枝を4手で処理する操作と $m=1,2,3$ の手順から等号を達成した。差 $k$ 以上を保証する構成の頂点数は $21k+57$ 以下から $9k+6$ 以下に改善した。既存の全探索14例と、葉数が混在する300例の構成手順で照合した。[定理と証明](research-round-13/edge-deletion-exact.md)

## 2026-12-05　第14巡：15問の再検査

問題01〜09・11〜16に各一つ以上の新しい検査を行った。[第14巡の数値・証明・再現手順](research-round-14/README.md)。主な進展は、01の六山Circular Nimの固定山 `b≤8` への圧縮拡張（境界231,840式をLeanで検査）、04のパス付きNim補完関数の行6の8列ブロック式、06のKeränen因子の34辺で全長1〜3三元符号を阻止する有限結果。14の候補14Cは頂点数7以下の全対象で反例なし。他の検査は有限範囲の観察で、原問の全称解答を追加したものではない。Open Math OSには13の厳密式を独立検証依頼し、結果待ち。Fableの独立査読は実行環境のCLIが未ログインのため未実施。

## 2026-12-02　問題13：辺の削除は fool's solitaire 数をいくらでも下げる（等級A候補）

**原典の問い。** Beeler–Rodriguez, *Fool's solitaire on graphs*, Involve 5 (2012), §5, p. 479 の (i) "How much can edge deletion lower the fool's solitaire number?" と (ii) "If n is large enough, does ED(n) = 0?"。原論文の例は減少幅1の3個だけ。問題13の出典である REGS ページの Question 3 も同じ趣旨。[原論文](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-s.pdf)・[REGS](https://dwest.web.illinois.edu/regs/foolsol.html)

**今回分かったこと。** 三角形 $a,b,d$ の $a$ と $b$ に $m$ 個ずつ枝をつなぎ、各枝に2枚以上の葉（総数 $L$）を付けたグラフ $G$ では $\mathrm{Fs}(G)=\alpha(G)=L+1$。辺 $ab$ を消した木では $\mathrm{Fs}\le L+(24-2m)/7$。したがって (i) 任意の $k\ge1$ に対し差が $k$ 以上の例がある。これが主結果。(ii) 前半の No は、原論文の定理3.3（$\mathrm{Fs}(K_{2,n-2})=n-3$）に辺を1本足して一手跳ぶだけで全ての $n\ge4$ について出るので、既知の定理からの直接の帰結として記録する。(ii) 後半は $\lim\mathrm{ED}(n)/i(n)=0$。連結度が独立数の2倍+2以上なら $\mathrm{Fs}=\alpha$ という補題とランダムグラフの評価による。証明は Astra、独立査読は Sol で判定 PROVED（[証明と査読](research-round-13/density.md)）。減少でなく増加の幅、問題13の本題（独立数の半分の下界）は未解決のまま。[1ページ](research-round-13/handoff.md)・[証明](research-round-13/edge-deletion.md)

**検証。** 全ての $m$ と葉数に対する証明（下界は明示手順、上界は跳躍7種類の出入りの数え上げ）。GPT-6.2-Astra の独立査読は PROVED。結論を伏せた GPT-6.2-Sol の独立計算13例と、こちらの3種類の全探索が一致。葉2枚ずつのとき差は $m=1..12$ で $0,1,2,2,3,4,4,5,6,6,7,8$（計算による確認）。[Astra](research-round-13/astra-review.md)・[Sol](research-round-13/sol-independent.md)

**既報との関係。** de Wiljes–Kreh の2023年のサーベイ §7.1 が両問を未解決として再掲（調査範囲は2021年12月まで）。ほか8文献に解答なし。修士論文2本と2022年以降の未索引の文献は未確認。受理は依頼者が原典との対応を確認した時点で記録する。

**同じ巡で棄却した標的。** 問題07原論文の Conjecture 4・13 は $n\le22$ の全数探索で（$n=4$ の `0101` を除き）破れなかった。[第13巡の記録](research-round-13/README.md)

**Astra の棚卸しが挙げた他の候補（こちらでは未検証）。** 問題04：Larsson–Manabe–Miyadera の Conjecture 3 は三つの族とも $n=1,2$ で式 (36) が破れ、減算量と山を $a$ 倍した無限族になるという主張。$n\ge3$ に限れば未判定で、原典の量化の読み方に依存する。問題05：原典 §5 (i) の「多項式時間で生成できるアルファベットサイズはあるか」には、同期文字列の決定的構成から Yes が従うという主張。既知定理の短い帰結。15問の脇の問いの一覧も同じファイルにある。[棚卸しの全文](research-round-13/gpt-inventory.md)

**次の一手。** Sol が返した別証明の概略（差 $\lceil(m-1)/3\rceil-1$ 以上、$n\ge33$）を検証する。葉2枚ずつでの差 $\lceil2(m-1)/3\rceil$ を証明する。辺の削除で値が上がる幅を調べる。TeX 原稿にする。

## 2026-12-02　問題10以外の補助命題45件と検証

問題01〜09・11〜16の15問に各3件、計45件の補助命題を設計した。各件に最初の計算、合同式または分野に応じた構造的障害、証明への道筋を記した。候補の真偽は一括して主張せず、検証済みの項目を分けてある。[一覧と検証](research-round-12/README.md)・[候補01〜05](research-round-12/candidates-01-05.md)・[候補06〜09・11](research-round-12/candidates-06-11.md)・[候補12〜16](research-round-12/candidates-12-16.md)

**主検証は問題07。** \(a,b\ge1,d\ge3\) の7ラン語 \(01\,0^a1^d0^b\,10\) には、相異なるアーベル平方が \(\lfloor n/4\rfloor+3\) 個以上ある。中央の1ラン長 \(d\) が奇数なら正確な個数式も得た。奇偶別の全称証明、独立査読、11,700語の全因子列挙を保存した。既存の対称族 \(a=b\) を左右非対称へ広げる部分定理であり、全二進語の予想と文献上の新規性は未解決・未判定。[証明](research-round-12/verification-07.md)・[独立査読](research-round-12/review-07-unequal.md)・[検算ログ](research-round-12/verify07.log)

問題04でも、パス付き三山Nimの補完関数の行5について \(b\ge20\) なら \(F(5,b+8)=F(5,b)+8\) をmexのブロック帰納で示した。別の合法手再帰の296局面と行0〜5の周期を照合し、帰納部分の独立査読を受けた。[証明と候補](research-round-12/candidates-01-05.md)・[査読](research-round-12/review-04.md)・[ログ](research-round-12/row5-check.log)

問題09の「偶数 \(n\ge6\) で素数辺の二部2因子がある」という初案は \(n=6\) で破れた。頂点2の二部次数が1である。候補を \(n\ge8\) に修正し、偶数 \(8\le n\le200\) で探索的に通過した。[候補と再現](research-round-12/candidates-06-11.md)・[ログ](research-round-12/candidate-checks-06-11.log)

## 2026-12-02　第11巡　原典の「脇の問い」を狙う探索と問題14関連の候補

第10巡までの成果は計算値の更新が中心だった。今回は問題10の成果（本体は未解決のまま、原典の脇にある量化の緩い問いに短い証明で答える）を見本に、各問の原典・後続文献に明記された問いを列挙し、答えられるものを探した。Open Math OS（`2026-math-workshop`）で siege-workflow・Kimi K3.1 Pro・Effort max・Ultramath の3チャット（09・11・12／13〜16／01〜08）を走らせ、成果物を取得して主要な主張を手元で検算した。[依頼文](research-round-11/os-prompts/) ・ [取得した成果物](research-round-11/os-results/) ・ [手元の検算](research-round-11/local-checks/)

**候補（問題14関連、原典の問いへの否定的解答）。** Mehrabian–Mitsche–Prałat（SIAM J. Discrete Math. 27 (2013)、arXiv:1211.2641）§3 の “in fact f(n) = b(n)?” に対し、10頂点16辺の good グラフで $f(10)=16>15=b(10)$、さらに $f(10\cdot 2^k)\ge b(10\cdot 2^k)+2^k$。グラフは Open Math OS の探索が見つけ、good 性（定義どおりの全探索で増加単純道86本・各順序対に高々1本、全85閉路に局所的極小2本以上）、上界、倍化構成（20頂点42辺・40頂点104辺）は手元で独立に確かめた。既報性は [MMP13] の被引用（Semantic Scholar）・OEIS・関連検索語の範囲で未見で、Google Scholar・MathSciNet・zbMATH の被引用一覧は未確認。問題14の本体（最短閉路長5以上の平面グラフ）には触れていない。[1ページ](research-round-11/edge-labeling/handoff.pdf) ・ [要約と再現手順](research-round-11/edge-labeling/handoff.md)

| 問題 | 今回得た主張と原典の問い | 手元の検証 | 既報性・残る確認 |
|---|---|---|---|
| 14 | $f(10)=16>b(10)$（MMP §3 の問いに否定） | 全探索2実装・証明を通読 | 照合範囲で未見。$n\le 9$ の $f(n)$ は未決定 |
| 05 | 派生：$k\ge 4$ 文字なら、十分長い shuffle square を全て避ける無限語が存在（Bukh–Zhou 型の数え上げ＋非対称 LLL＋Kőnig）。原典の4文字予想は未解決 | 証明を通読、数え上げ補題の独立性を確認 | 主張は未見。数え上げは He–Post Theorem 5.1 に既報。$k\ge 6$ は既知から自明 |
| 13 | $ED(n)\ge\lfloor (n-3)/2\rfloor$（Beeler–Rodriguez §5(ii)「$n$ が大きければ $ED(n)=0$ か」に否定） | $p,q\le 4$ の全探索・証明を通読 | 明示した文献は未見。Loeb–Wise の join 公式と $K_{n,m}$ の公式から同種の例が出るとの指摘あり（未検証） |
| 07 | Fazekas ら予想4の等号条項は `abab` で偽、定理8(b)の一覧に `ababab`・`aaba`・`abaa` が漏れている | 再計算で一致。$n\le 14$ で等号条項の反例は $n=4$ のみ | 原文一致を確認。論文自身の Table 1・2 と矛盾。外部の既報は未確認 |
| 04 | Larsson–Manabe–Miyadera 予想3(b) の式(36) は $S=\{1,3,5\}$、$x=6$ で偽（閾値が1ずれている） | 再計算で一致 | 原文一致を確認。先行報告の検索はしていない |
| 12 | OEIS A352641 の問い：mod $n$ 版 Van Eck 数列は全ての $n$ で最終的に周期的（有限状態の鳩の巣） | 証明を通読 | OEIS に証明の記載なし |
| 09 | 予想3.16は「$n^2-n$ 未満に $n$ を法として $-1$ と合同な素数が2個以上」を含意し、Linnik 型の既知評価（GRH 下を含む）では届かない。$n\le 6000$ で次数2未満は $n=5,13$ のみで原典の例外と一致 | 計算と文献値の照合（OS 側） | Sun 自身の注記の有無は未確認。予想3.8・3.3(ii)・3.10(ii) の反証は GitHub に既報あり |
| 02 | 二山の Grundy 値 $1+((a-1)\oplus(b-1))$（出典は GitHub README の予想） | 証明を通読、$a,b\le 40$ で一致 | 帰納法で数行。成果には数えない |

**成果にしなかったもの・未検証。** 問題16の凸多角形の共通展開図の不存在証明は OS 側の独立査読で誤りが見つかり撤回。問題01（simplicial Nim の倍加の逆）、03（補助主張 BB-3）、06（Lean 再ビルド）、11・12 の派生命題、15（一般位置）、09 の対数窓の定理は OS 側の主張のままで、手元では追っていない。

**次の一手。** 14は MMP の被引用一覧（Google Scholar・zbMATH）の照合と $f(n)$（$n\le 9$）の決定。05は $k=3$ で長い shuffle square 因子が不可避かどうか。13は Loeb–Wise からの導出の確認と、既知の族に含まれない例としての位置づけ。

## 2026-11-30　第10巡

問題01〜09・11〜16の15問で、各一つ以上の新しい試行を実行した。等級Aに該当する新しい解答は得られていない。等級Bは問題04の状態数下界と、問題05の第2固定点に限定したFIFO幅の改善。いずれも原典の条件を照合し、下表に証拠を保存した。Hexagon Mathへの原稿候補では、04の状態数の数え方と、15の公表点配置を変更しても残る不均衡の障害を優先する。[04の要約](research-round-10/pass/handoff.md)・[05の要約](research-round-10/words/handoff.md)・[15の要約](research-round-10/geometry/handoff-15.md)・[Hexagon Mathの投稿方針](https://hexagonmath.org/about)

| 問題 | 第10巡の結果と適用範囲 | 次の一手 |
|---|---|---|
| 01 Circular Nim | 第2山≤7、他の固定山は従前どおり。境界137,088式をLeanで確認。固定山 (1,5,1,1) では周期8の下位入力から勝敗の周期16が生じる。[再帰と反復写像](research-round-10/games/README.md) | 周期がさらに倍増する固定山の組を探す |
| 02 四山Gale | 昇順の (2,3,c,d) が必敗になるのは、同じ4連続ブロック {4k+1,…,4k+4}（k≥1）の端同士か中央同士。最大山48の合法手計算で対象1,081局面が一致。[無限範囲の証明](research-round-10/gale/README.md) | Brouwer・Guyの部分解析を確認し、頭 (2,4) を調べる |
| 03 Global Fibonacci Nim | (3,4,c) で無制限必敗へ直接移れるのは c=0,1,2,3,4,6,7 のみ。原著の補完値表と定理からの帰結。[証明と原典](research-round-10/games/README.md) | 残る c の有限上限付き勝ち手の周期を調べる |
| 04 パス付き三山Nim | **等級B**。公表下界14,172。前巡140,213から **149,423** へ。全三座標を128未満に広げ、1,963群の14,270本で旧代表を細分。別解で共通接尾辞への応答を照合。[証拠と再現](research-round-10/pass/README.md) | 新証書をLeanで再検査し、さらに広い立方体の費用を見積もる |
| 05 Shuffle square | **等級B（第2固定点のみ）**。同じ長さ37の固定点・全非空因子で公表30、前巡33から **FIFO幅34以下** の排除へ。478,174,267状態を検査。長さ35の第1固定点については幅33の証明がある。[証書検査](research-round-10/words/34b-check.log)・[今回の範囲](research-round-10/words/README.md) | 第1固定点の分岐閉包を完了し、両固定点での判定に進む |
| 06 アーベル平方回避 | 三元長さ1〜4を許し、既出の34辺の符号のうち任意の5像まで変更しても35辺に延ばせない。[探索](research-round-10/words/edits.log) | 6像以上の変更か、局所制約の枝刈りで全符号を調べる |
| 07 平方因子数 | 7ラン族の中央の1ランを長さ4から5にすると、相異なるアーベル平方が中央に隣接する零ランの長さ a 個だけ減る。二変数の個数式を証明。[証明](research-round-10/words/defect-proof.md) | 左右の零ラン長が異なる場合の個数式を求める |
| 08 加法平方 | 第13反復まで4回の持ち上げに共通な半径を調べた。4方向の順に469、1300、2048以内では不可、231。[範囲と証人](research-round-10/words/radii.log) | (7,3) でどの世代の条件が2048を超えるかを特定する |
| 09 Sunの素数円 | 二辺挿入の区間別の十分条件を導き、既存899段のうち884段を幅2以上の集計で認証。[証明と結果](research-round-10/games/README.md) | 円を構成する前に十分条件を保証できるか調べる |
| 11 Stanley数列 | 任意の添字 k で、幅 w の区間端点による添字対の計数誤差は w(k−1) 以下。k=32,768で基準増分を保証する旧側分割は128から64へ。[証明と実測](research-round-10/games/README.md) | 全ての十分大きな二冪に通る増分下界を得る |
| 12 Van Eck数列 | 42件の初出のうち、文字別の対数・最大値・1〜3次モーメントで40件を認証。残る2件では同じ集約量を持ち零がない反例多重集合を得た。[下界と限界](research-round-10/games/README.md) | 出現順序を使い161と1673を調べる |
| 13 Fool’s Solitaire | 深さが異なる複数の腕を混在させた木で、根を穴にして開始し、所要数の駒を残す一般手順。6,200木で照合。[構成](research-round-10/geometry/README.md) | 腕の途中にも枝がある木へ広げる |
| 14 Good edge-labeling | 前巡に固定順序で失敗した3接合を、右側パッチの接する辺の比較を1個変えて修復し、全50接合で証人を得た。[順位と証拠](research-round-10/geometry/README.md) | 任意の二パッチで許すべき順序の変更を特徴付ける |
| 15 平衡直線 | 公表21点と少なくとも19点を共有する任意の24点集合に、点数差2以下の決定直線が存在。全210通りの2点削除を厳密検査。公表21点を含む26点の場合も、前巡の1,847万組の列挙を交点次数の議論に置き換えた。[投稿候補の要約](research-round-10/geometry/handoff-15.md)・[独立査読](research-round-10/geometry/review-15.md) | 旧点3個以上を除いた場合の容量を検査する |
| 16 立方体のrefolding | 正四面体に必要な無理傾斜が入る区間を求め、公表帽子の切断片の円板性を認証。上帽子の半回転による貼合せは未解決。[傾斜区間と検算](research-round-10/geometry/README.md) | 当該切断片の境界辺を再同定し、半回転での整合を検査する |

Fableは問題04で接頭辞と接尾辞を同時に置換する条件を確認した。今回の定期実行ではCodex内ブラウザに接続できず、Open Math OSでの照会は実行できなかった。[相談と接続結果](research-round-10/consultation/README.md)

## 2026-11-29　第10巡（11月29日版）の結果と次の一手

> 取り込み時の注記（2026-12-05）。この節と [research-round-10-nov29/](research-round-10-nov29/) は、11月29日に手元で実行した第10巡の記録で、上の「2026-11-30　第10巡」とは別の実行である。未コミットのまま残っていたものを、内容を変えずに別名のフォルダで取り込んだ。リンク先のフォルダ名だけを書き換えている。数値・判定は11月29日時点のもので、その後の巡と照合していない。

問題01〜09・11〜16の15問すべてを新たに検証した（問題10は対象外）。外部ツールについては、Open Math OS（`2026-math-workshop`）が利用不可状態であることを依頼者がチャットで確認し、Fable（`ask-claude-fable`）も本環境未導入のため、理由を [外部ツール記録](research-round-10-nov29/review/external-tools.md) に残してローカルで完結させた。

今回の **等級B候補** は問題04の **1,833,381状態以上**（公開短報付録A・定理2の固定順上位桁DFA、任意の先頭零列許容の同条件で、公表値 14,172・第4巡受理値 137,116・第9巡 140,213 を大幅に更新）。ハッシュ衝突仮定を使わない 4096×4096 表の厳密証書を非ビットセットDPおよび $160^3$ 直接合法手DPで照合し、さらに共有文脈なしの独立監査サブエージェントが新規実装（$180^3$ 直接合法手DP含む）で全証書を再検証し、既知論文・第9巡からの **3行以内の導出は不可能** と判定した（4096表版の Lean 4 カーネル形式化は環境外の課題として残る）。また問題05では第2固定点 $\varphi_2$ のみ FIFO 幅34を排除・独立検査した（$\varphi_1$ は60秒制限で `sweep 1` 途中に時間切れ）。[04の1ページ引き渡し](research-round-10-nov29/pass/handoff.md) ・ [第10巡独立監査査読](research-round-10-nov29/review/independent-review.md)

| 問題 | 第10巡の成果・障害と範囲 | 証拠・再現 | 残る問い・次の一手 |
|---|---|---|---|
| 01 Circular Nim | $b\le 7$ まで対角周期・開始点・幅を拡大し、全137,088境界式を通過。$P(b)=(1,2,4,8,8,16,16,16)$ であり、$b=5$ での周期倍増は3個のスライス `(1,b,1,e)` ($e\in\{1,2,3\}$) のみが駆動することを特定。 | [circular01.cpp](research-round-10-nov29/games/circular01.cpp) ・ [log](research-round-10-nov29/games/circular01.log) | $b=8$ で周期が32へ倍増するか、`(1,b,1,e)` の転移行列で証明する |
| 02 四山Gale | 第4巡 `RowArray31.lean` の全 **528タイル**（52,360局面・1,594必敗）で局所合法手再帰を全件一致検証（408タイルが $\le 160$ 局面）。原問A8領域 $3\le a<b<c<d\le 127$ では 65,736 必敗局面の 96.70%（63,565件）が非XOR。 | [verify_all_tiles31.py](research-round-10-nov29/gale/verify_all_tiles31.py) ・ [gale_a8_defect.cpp](research-round-10-nov29/gale/gale_a8_defect.cpp) ・ [README](research-round-10-nov29/gale/README.md) | 残る重タイル120個の分割証明と全体合成の Lean 4 ビルド |
| 03 Global Fibonacci Nim | $(3,4,c)$（$0\le c\le 1000$）を全計算（$\le 60$ は第9巡と一致）。必敗0・直接P手7・上限依存994で常に最小必勝初手 $k^*(c)\in\{1,2,3\}$。Zeckendorf最小項 $z_{\min}=2\Rightarrow 2$、`[1,3,...]`$\Rightarrow 3$、他 $\Rightarrow 1$ が 1001/1001 全一致。 | [fib_nim_34.cpp](research-round-10-nov29/games/fib_nim_34.cpp) ・ [rule](research-round-10-nov29/games/fib_nim_34_check_rule.cpp) ・ [log](research-round-10-nov29/games/fib_nim_34_rule.log) | 任意の $c\ge 0$ に対する Zeckendorf 法則の帰納的証明 |
| 04 パス付きNim | 同条件1024表3腕和で 141,035 状態、さらに $4096^2$ 表（最大値 $5,622<8,192$）と10桁接頭辞＋0..4列（3腕対称）の厳密非ハッシュ証書により **1,833,381状態以上**（`1,125,517+614,753+93,111`）を二重DPと独立監査で認証（**等級B候補**）。 | [handoff.md](research-round-10-nov29/pass/handoff.md) ・ [witnesses_4096.bin.gz](research-round-10-nov29/pass/witnesses_4096.bin.gz) ・ [audit](research-round-10-nov29/review/independent-review.md) | Lean 4.35 環境での4096表形式化と [ThreeArms1024.lean](research-round-10-nov29/pass/ThreeArms1024.lean) 検証；有限DFAの存否 |
| 05 Shuffle square | $\varphi_1$ の幅33急増は頂点614（18.09倍、長28–30）が主因と特定。$\varphi_2$ は **FIFO幅34**（4,168,200分岐キュー、478,174,267状態、`completion=false`）を独立再検証済み。$\varphi_1$ 幅34は60秒プローブで `sweep 0 = 3,161,429` キュー（`33a` の 1.91倍）を出して `sweep 1` 途中に時間切れ。 | [34b.delta.gz](research-round-10-nov29/words/34b.delta.gz) ・ [34b-check.log](research-round-10-nov29/words/34b-check.log) ・ [34a-probe.log](research-round-10-nov29/words/34a-probe.log) | 長時間実行（推定30–60分）または頂点614分割による $\varphi_1$ 幅34完走 |
| 06 アーベル平方回避 | 像長1〜2の全開始位置 `s=0..66` で `s=47` の **28辺** が `s=0`（31辺）より短い障害と判明（末尾35件は終端到達、20件は10Mノード打切り）。`s=0, 35辺` の1対長4許容探索は5Mノード上限（`res=-1`）で打切り。 | [p06_starts_and_len4.cpp](research-round-10-nov29/words/p06_starts_and_len4.cpp) ・ [log](research-round-10-nov29/words/p06_results.log) | 1対長4許容（`s=0, 35辺`）の高ノード予算再探索（再開点 `budget>5M`） |
| 07 平方因子数 | 内部ラン長を変えた5変数族 $0^s 1^b 0^a 1^d 0^a 1^b 0^t$ で、通常平方は小規模400件が不足するが、正規ラン型ごとの重複なし明示アーベル平方下界を導出し、1,125件で真値以下、計16,125件すべてで $\lfloor n/4\rfloor+1$ 以上を確認。 | [prove_07_closed.py](research-round-10-nov29/words/prove_07_closed.py) ・ [log](research-round-10-nov29/words/prove_07_closed.log) | この5変数アーベル平方不等式の Lean 4 証明化と任意ラン数への拡張 |
| 08 加法平方 | 3段生存構造を分類し、方向 `(8,3)` と `(1,-7)` で **4段階持上げ（第9〜13反復、語長 7,685,443）** を達成（最小半径 **231**・**469**）。独立Pythonスクリプトが各世代の全ブロック文字数・ずれを検証。 | [radius_analysis.cpp](research-round-10-nov29/words/radius_analysis.cpp) ・ [verify_08_gen13.py](research-round-10-nov29/words/verify_08_gen13.py) ・ [log](research-round-10-nov29/words/verify_08_gen13.log) | 第13反復の `(7,2),(7,3)` 追跡と定半径無限延長の可否 |
| 09 Sunの素数円 | 奇偶延長列を $n=1000,1001$ から **$n=2000, 2001$**（各500段、全辺素数検証済み、最小両立辺10・13）へ延長。弧反転なしの独立2辺細分は偶奇障害で 0/500 段しか成立しないことを証明。 | [prime_circles10.cpp](research-round-10-nov29/games/prime_circles10.cpp) ・ [circle-2000.txt](research-round-10-nov29/games/circle-2000.txt) ・ [circle-2001.txt](research-round-10-nov29/games/circle-2001.txt) | $2\%$ 密度の経験則を説明する連結2辺反転の十分条件 |
| 11 Stanley数列 | $S(0,4)$ を $k=131,072$（$a_{131072}=549,072,914$）まで生成し、全 $16\le k\le 65,536$（65,521点）で $\mu_{2k}-\mu_k \ge 607/9990$ を確認（$k=65,536$ は `1.82095`）。最小分割数 $M^*(k)$ は $32,768$ で128だが $65,536$ で32に回復。 | [stanley11.cpp](research-round-10-nov29/games/stanley11.cpp) ・ [stanley11_blocks.cpp](research-round-10-nov29/games/stanley11_blocks.cpp) ・ [log](research-round-10-nov29/games/stanley11_blocks.log) | 3冪跳躍区間間の端点評価誤差の漸近上界化 |
| 12 Van Eck数列 | $10^7$ 項まで計算し全51件の記録更新を検査（$10^6$ 超の新規10件すべて通過、計45/51）。第9巡の `lb_bonf > 0` が「証人文字の等値対が唯一（`pairs_w == 1`）」と **51/51 全件同値**であることを証明。 | [vaneck12.cpp](research-round-10-nov29/games/vaneck12.cpp) ・ [vaneck12_check.cpp](research-round-10-nov29/games/vaneck12_check.cpp) ・ [log](research-round-10-nov29/games/vaneck12_check.log) | 2対以上出現する記録（6件）に対する2次包除／実行間隔下界 |
| 13 Fool’s Solitaire | 深さ1・2・3混在木で、$m_1\ge 1, L=3$ の根占有不能例および深さ2単独（$m_3=0$）の根占有上限（$L=3$ で4、$L=4$ で5）をBFSで特定。一方 $m_3\ge 1$ かつ $P+\lceil L/2\rceil \ge m_2+m_3$ なら深さ2・3混在の 1,966 木すべてで根占有かつ $\lceil\alpha/2\rceil$ 以上を構成検証。 | [mixed_arms13.py](research-round-10-nov29/geometry/mixed_arms13.py) ・ [mixed_verify13.py](research-round-10-nov29/geometry/mixed_verify13.py) ・ [mixed_construct13.py](research-round-10-nov29/geometry/mixed_construct13.py) | 根非占有を許す場合の $m_3=0$ 全木構成 |
| 14 Good edge-labeling | 第9巡の失敗3配置 `(4,2,+1)`, `(4,4,-1)`, `(3,3,+1)` すべてが片側パッチ `L` の **1回の互換（`k=1`）** のみで良い辺順序を持つことを発見し、2種の全始点増加道チェッカー（`good()` と独立DFS）で検証。 | [flip14.py](research-round-10-nov29/geometry/flip14.py) ・ [flip14.log](research-round-10-nov29/geometry/flip14.log) | 3端子界面の同値辺を強制しても反例が出ない平面パッチ探索 |
| 15 平衡直線 | 21点配置の18共線式の厳密 $\mathbb{Q}$ ヤコビアン階数は **24**（非射影自由度 **10**）。次数1の3点 `(0,15,19)` を動かす有限変形64通り中、差2以上を保つ27変形はすべて18直線・76交点・15強制点集合 $U$ をそのまま保存し、差3以上は0件。 | [deform15.py](research-round-10-nov29/geometry/deform15.py) ・ [deform15_check76.py](research-round-10-nov29/geometry/deform15_check76.py) ・ [log](research-round-10-nov29/geometry/deform15_check76.log) | 次数2・4・5点を動かす残りの7自由度での共線解消変形 |
| 16 立方体と正四面体 | 面積6正四面体格子と白川図4帯モデル（$|\det(V,W)|=3$）を結び、$N=1$ 解 $x=\sqrt{2\sqrt{3}-9/4}$ と $N=3$ 解を特定。無理数傾き（近似 $10^{-8}$）でも `clip` の円板連結性（$\chi=1$）は保たれ、真の障害がキャップ自体の無理数半回転中心構成にあることを分離。 | [irrational16.py](research-round-10-nov29/geometry/irrational16.py) ・ [irrational16_cut.py](research-round-10-nov29/geometry/irrational16_cut.py) ・ [log](research-round-10-nov29/geometry/irrational16_cut.log) | 非対称キャップの有限近似列で連結性と半回転中心位置を両立させる設計 |

各分野の再現手順は [パス付きNim](research-round-10-nov29/pass/README.md) ・ [Gale](research-round-10-nov29/gale/README.md) ・ [ゲームと数列](research-round-10-nov29/games/README.md) ・ [語と符号](research-round-10-nov29/words/README.md) ・ [組合せ幾何](research-round-10-nov29/geometry/README.md) にまとめた。

## 2026-11-27　第7〜9巡の結果と次の一手

問題01〜09・11〜16を各巡で1回ずつ扱った。原典の同じ条件で公表値を改善した提出候補は、問題04の **140,213状態以上** と問題05の **両固定点でFIFO幅33以下を排除**。前者はLeanの完全な下界証明、後者は無限語を有限グラフで覆う論証とC++による全層の証書検査である。独立Solが04の最終定理を再コンパイルし、05の幅32・33の全4証書を再生した。既報との比較は照合した文献の範囲に限る。今回、原問の全面解決として登録した項目はない。[04の1ページ](research-round-9/pass/handoff.pdf)・[05の1ページ](research-round-9/words/handoff.pdf)・[独立査読と3行での導出可能性](research-round-9/review/sol-review-04-05.md)

| 問題 | 第7巡 | 第8巡 | 第9巡 | 次の一手 |
|---|---|---|---|---|
| 01 Circular Nim | b≤5で対角周期8のラベルに反例 | 周期16・開始21・幅7で全域を還元 | b≤6、開始34・幅8。境界108,528式をLeanで検査。実盤面363,888個も一致。[証明](research-round-9/games/README.md) | bの増加に伴う周期倍増を説明する |
| 02 四山Gale | 元表5,456行のフラグをLeanで一致確認 | 元表の(0,15)タイル153局面を検証 | 正の(15,15)、(30,30)の計156局面もLeanで検証。別DPでは全52,360局面が一致。[証明と範囲](research-round-9/gale/README.md) | 未検証のタイルをまとめてLeanで合成する |
| 03 Global Fibonacci Nim | 257≤b≤320の18,528対すべてに必敗補完 | 同じ証人から箱外17,172対を認証 | 最大山60以下で4,641局面は勝つために相手の取り数の上限を使う。[集計](research-round-9/games/complements.log) | (3,4,c)の取り数上限の型を分類する |
| 04 パス付きNim | 全532群を独立再現。共通接尾辞テストは594〜619個 | 139,820状態の下界をLeanで証明 | 第3山の接頭辞を127まで広げ、577群を3,674種へ細分し140,213状態。[引き渡し](research-round-9/pass/handoff.md) | 第1・第2山側の拡張と同じ接尾辞で比較する |
| 05 Shuffle square | 第1固定点で幅32を排除 | 第2固定点でも幅32を排除 | 両固定点の全非空因子で幅33を排除。[証書と範囲](research-round-9/words/handoff.md) | 第1固定点で増加した分岐を特定し幅34を試す |
| 06 アーベル平方回避 | 12対のうち2対だけ3文字、残り2文字の全符号で失敗 | 長さ2・3の自由な混在でも失敗 | 長さ1〜3の全39¹²符号は種語の先頭35辺で失敗し、34辺には通過例。[最短性](research-round-9/words/README.md) | 同じ36文字で長さ4の像を許す |
| 07 平方因子数 | 7ラン族の両端の総和制約を外す | 任意の両端をもつ指定7ラン族で文字列の下界をLeanで証明 | 内部が同じ周期の2m+1ラン族（m≥3）で相異なる普通の平方が⌊n/4⌋+1個以上。[証明](research-round-9/words/README.md) | 内部の1個のラン長を変える |
| 08 加法平方 | 4方向の1回の持ち上げで最小半径151,314,165,129 | 2回共通は308,314,319,179 | 3回共通は429,1300,1113,225。第9〜12反復で親を選び直す条件。[証人](research-round-9/words/radii.log) | 次世代で最大の増分を生む方向を検査する |
| 09 Sunの素数円 | 50個の円に合計1,708通りの二辺切断延長 | 奇偶の延長列が1,001と1,000に到達 | 899段の各出発円からの最少切断数は262段で1、637段で2。[判定](research-round-9/games/README.md) | 二辺切断が可能な円の構造的十分条件を求める |
| 11 Stanley数列 | 最終の二冪でも旧128・新256分割が下界を保証 | 12個の二冪で必要な分割数を算出 | 全16≤k≤32,768で倍増時の被覆度増分が607/9990以上。[正確な集計](research-round-9/games/stanley.log) | 端点評価の誤差を無限範囲で抑える |
| 12 Van Eck数列 | N≤100万で倍長期限の失敗区間は従前の2区間のみ（N≥100） | 初出53・127以前の等値対の遮蔽を全数検査 | 文字別の対数から内部の出現数を引く下界で42件中36件を認証。[下界と6件の失敗](research-round-9/games/van.log) | 内部の重複を補正する |
| 13 Fool’s Solitaire | 二腕に付けた道を長さ2〜11で探索 | 二腕と任意長L≥3の道で根を占有する構成 | 深さ3の任意本数m≥2の腕でもP+⌈L/2⌉駒。Pは腕の葉の総数。[構成](research-round-9/geometry/README.md) | 異なる深さの腕を混ぜる |
| 14 Good edge-labeling | 二つの固定局所順序の8種のブロック順が通過 | 同じ接合では全114,078,265,272,620,649,000混合順が通過 | 外周の端子を移した50配置中47に固定局所順序の延長、3配置はこの制約下で不可能。[証拠](research-round-9/geometry/README.md) | 3配置で局所順序も動かす |
| 15 平衡直線 | 差3以上なら旧15点に新点を2個以上通る直線が必要 | 新5点を旧直線の76交点へ還元 | 固定21点への任意5実点追加で差2以下の直線が必ず残る。18,474,840組を照合。[還元と独立検査](research-round-9/geometry/README.md) | 旧点を動かしたときの強制交点を調べる |
| 16 立方体のrefolding | 固定した帽子で二乗辺長の最大を最小にするずれを決定 | 半回転中心の許容選択でも最適な水平成分を決定 | 半回転の二中心の非零距離の二乗が有理なら、同じ平面展開の正四面体格子上の二頂点になれない。[証明](research-round-9/geometry/README.md) | 中心間距離を変えられる連結な切断片を探す |

各巡の再現手順は、[第7巡のゲーム](research-round-7/games/README.md)・[語](research-round-7/words/README.md)・[幾何](research-round-7/geometry/README.md)、[第8巡のゲーム](research-round-8/games/README.md)・[語](research-round-8/words/README.md)・[幾何](research-round-8/geometry/README.md)、[第9巡のゲーム](research-round-9/games/README.md)・[語](research-round-9/words/README.md)・[幾何](research-round-9/geometry/README.md)にある。公開問題についてはOpen Math OSで09の量化と必要辺を、Fableで03の補完値の一意性を照合した。[Open Math OSの記録](research-round-9/games/open-math.md)・[Fableの記録](research-round-8/games/fable.md)

## 2026-11-27　第6巡　15問の試行と引き渡し

今回の範囲は01〜09・11〜16。問題04で固定順・上位桁読みの正しい三山Nim判定機械の下界を、受理済み137,116から137,870へ更新した。これが今回新しく得たB候補である。問題05では公開短報の二つの固定点の全非空因子について、第1巡で計算した幅31を独立に再生できる証書にした。公表幅は30で、今回の寄与は証書とその独立検証。01・08の従前の受理判断は保留のまま、今回はそれぞれ別の問いに取り組んだ。[05の引き渡し](research-round-6/shuffle/handoff.pdf)・[04の引き渡し](research-round-6/pass/handoff.pdf)・[独立Solの査読](research-round-6/sol-review.md)

| 問題 | 今回得た証拠 | 残る問い・次の一手 |
|---|---|---|
| [01 六山](research-round-6/games/circular.log) | 第2山を5まで広げると、開始7・周期8・飽和幅6の候補は局面 (0,5,1,0,0,7) で局所再帰と矛盾。実盤面50,784個で直接計算を照合した。 | 飽和幅7でも8件残る。第4・6山の差で分ける領域の境界を変える。 |
| [02 Gale’s Nim](research-round-6/gale/) | 最大山31、(0,15) の153局面で合法手の計算と証書が一致し、必敗は7局面。正の三山5,456行について補助ビットの171件も照合し、ビット表示による153局面の再帰はLeanで検証した。 | 元表とビット表示の全行同一性は、Leanで1,218秒を経て未完。小区間の同一性に分割し、元のタイル定理に接続する。[追加試行](research-round-6/gale/row-identity.log) |
| [03 Fibonacci Nim](research-round-6/games/complements256.csv) | (a,256) の全257対に補完値を構成し、二つの実装で一致。最大は (187,256) の1,805。 | 次の列または既知例外 (3,4) の構造を調べ、無限範囲で補完不成立を判定する。 |
| [04 パス付き三山Nim](research-round-6/pass/README.md) | 旧署名が全零の1群を4列の共通接尾辞で755群に分けた。137,115＋755＝137,870。全532群の分割を使う139,820は追加の計算値。 | 他の531群も既存代表との非重複を検証する。有限機械の存在は未解決。 |
| [05 shuffle square](research-round-6/shuffle/README.md) | 幅31の証書を2固定点で独立に受理。142,306,503状態と147,699,581状態について空への復帰なし。 | 32文字＋長さを表現できる符号化で再生し、幅32を調べる。幅無制限での回避性は未解決。 |
| [06 Mäkelä](research-round-6/words/mixed-pair-check.log) | 12対のうち一つだけ像長3、他を2とする全10,167,463,313,316割当が最長48文字で禁止平方を生じた。 | 長くする対を複数にしたときにも局所障害が残るか調べる。 |
| [07 7ランの平方](research-round-6/words/PaddedRuns.lean) | (a+x,b,a,b,a,b,a+y)、a,b>0、x+y<b の無限族で相異なる平方が ⌊n/4⌋+1 個以上。先頭文字とラン長による記述子の単射もLean化した。 | 一般の7ランで算術下界を実際の相異なる因子に写し、異なる窓からの重複を除く。 |
| [08 別の親からの持上げ](research-round-6/words/README.md) | 親の周期4,096〜4,108、半径128で63/67方向が第10反復へ持ち上がる。残り4方向は27親を全検査。63例のうち14例は第11反復にもつながった。 | 4方向で必要な半径の最小値を調べる。保留中の有限二進語の申請とは別の実験。 |
| [09 素数円](research-round-6/games/prime.log) | 101≤n≤150の全50例で、番号交換0回の基本円で既に素数だった辺を全て保つ素数円を構成した。 | 基本円の固定道成分を任意のnでつなぐための十分条件を求める。 |
| [11 Stanley数列](research-round-6/games/stanley.log) | S(0,4) の添字65,536の項は118,015,337。k=32,768の倍増では平均被覆度が約0.4045増えたが、計画の粗い下界は約−0.0692。 | 分割を細かくして端点近くの対の寄与を数え、下界の誤差を評価する。 |
| [12 Van Eck数列](research-round-6/games/van.log) | 100≤N≤100,000の99,901件で「最小未出値は2N項以内に出る」が125件破れた。最初はN=670、値53の初出が0始まりの添字1,485。 | 距離53の等値対の内部に同じ値が現れる回数を、初出が遅れる他の例と比較する。 |
| [13 Fool’s Solitaire](research-round-6/geometry/Broom13.lean) | 5頂点の道の端に葉数p,q≥1の二枝を付けた直径7の木で、最大終局駒数はα−1＝p+q+3。根を占有する5手を与え、上界を25例の逆探索に還元した。 | 枝の先端構造を変え、同じ根占有条件で他の木に接合できるかを調べる。 |
| [14 良い辺ラベル](research-round-6/geometry/patch14.py) | 異なるパッチの接合で、マッチングカットのない49頂点78辺・最短閉路長5の平面グラフを得た。全始点から増加する単純道を検算し、良い辺順序を確認。 | 三つの接合端子間の道に必要な順序制約を抽出し、他の接合に移す。 |
| [15 平衡直線](research-round-6/geometry/README.md) | 既存21点に相異なる新しい3点を任意に足しても、点数差≤2の決定直線がある。旧点の入射をLeanでも検査し、代表点の位置に依存しない被覆の矛盾を示した。 | 別の基底配置に替え、各点を通る5点以上の直線が足りるかを先に判定する。 |
| [16 立方体と四面体](research-round-6/geometry/strip16.py) | 図4の有理格子近似で切断片は面積6の円板。大域貼合せの四単面体の対辺は約1.860812が1対、約1.861409が2対。 | 分母を変えた近似列で連結性・境界の単純性を保つ条件を調べる。正四面体への1段階変形は未解決。 |

ゲーム・数列の再現手順、語の形式証明、幾何の全称命題と有限検査を個別に記した。Open Math OSでは公開短報の定理1を査読し、文脈と因子の数を現地で再計算した。問題02の未公表の証書と査読ファイルの書き出しは自動承認で止まったため、問題02はローカルで検証し、外部レビューは画面に返った範囲を記録した。[ゲームと数列](research-round-6/games/README.md)・[語の証明・再現](research-round-6/words/README.md)・[幾何の証明・再現](research-round-6/geometry/README.md)・[Open Math OSとFableのレビュー](research-round-6/shuffle/audit.md)

## 2026-11-27　問題15の既報と次に調べる点数

12点例に3点を加える探索は、追加点を自由に動かしても決着している。Subercaseauxらは、奇数19点以下では全決定直線で両側の点数差が2以上となる配置が存在しないと示した。12＋3＝15点には必ず差1以下の決定直線がある。第4巡で調べた代表点の計算を、セル内部で再度行う必要はない。[原著 §6.3](https://arxiv.org/html/2506.00224v1#S6.SS3)・[第4巡で調べた配置](research-round-4/geometry/15/proof.md)

Subercaseauxは2026年10月、123点で全決定直線の差が3以上になる配置を共同研究で得たと発表した。11月27日に著者名と「123 points」「3-everywhere-unbalanced」で調査した範囲では、厳密座標と検証可能な論文は未確認。次は21点例に3点を加えた24点を扱う。実現すれば必要点数の改善候補となる。原問は全ての点集合に対する差100以下の直線の存在を問う。[著者の発表](https://x.com/b_subercaseaux/status/2113040332309082122)・[同じ発表の閲覧用写し](https://teapawt.net/b_subercaseaux/status/2113040332309082122)・[原問75](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=36)・[15問の計画](RESEARCH_PLAN.md)

## 2026-11-27　問題01に関連するSetNim予想2の判定

Kadam–Dufour–Heubach §8の予想2について、非零の不変ベクトルを持つ5山ゲームから、それを持たない三山Nimへの縮約を確認した。原典の定義3.1で零ベクトルまで認めると予想は自明に真となる。別セッションのSolが1996年のEhrenborg–Steingrímssonの系6.3からの短い導出を特定したため、既知結果の帰結として記録する。六山そのものの分類は未解決。反例の形式証明、5山という最小性の規約、8山版の検算範囲を照合記録に残した。[独立検証と再現コマンド](research-round-5/setnim-conjecture2/AUDIT.md)

## 2026-11-26　第4巡の再開点

01と08は依頼者の判定保留、10は対象外。02・03・04・05・06・07・09・11・12・13・14・15・16に新しい手を割り当てた。公式カタログの `siege-workflow`、`lean-workflow`、`lean-statement-audit` の本文を確認。問題02は既存のOpen Math OSプロジェクトのチャット先頭行に `/skill lean-workflow` を置いて再開した。ラウンドの区切りをまたいで計算を続け、Open Math OSの終了報告と全405ファイルのZIPを回収した。問題04は依頼者が原典の定理2との対応を確認し、等級Bとして確定した。[公式カタログ](https://skills.openmathmodel.org/index.json)・[問題02の実行記録](research-round-4/gale/os-round4.md)

| 問題 | 試行と証拠 | 残る問い・次の一手 |
|---|---|---|
| [02](research-round-4/gale/README.md) | ローカルで最大山23の全331,776局面を使い、75接頭辞の全2,775対を区別するLean証明が完走。Open Math OSでは最大山15の整列済み全3,876局面で圧縮表と勝敗が一致。MacでOS原版の全279モジュールを再ビルドし、別証明でも確認。最大山1,023の1,535,997状態と、幅6代表を増やした2,718,472状態の識別は外部計算で再現。[Lean検証](research-round-4/gale/os-round4.md)・[外部検算](research-round-4/gale/numerical-replay.md) | 最大山31の重いタイルをさらに分割し、大箱の勝敗表と接尾辞の識別をカーネルで接続する。[OSの証書ZIP](research-round-4/gale/gale-round4.zip) |
| [04](research-round-4/pass/large-handoff.pdf) | 固定順・上位桁読み・任意の先頭零列を許す同じ有限DFAで、公表14,172 → 137,116状態。勝敗256モジュール・署名536モジュールと最終定理をLeanで検証。別実装で全27,331,964判定が一致。[証明・ログ・ZIP](research-round-4/pass/README.md) | 依頼者が等級Bとして確定した。残る問いは有限DFAの存在と、存在する場合の最小状態数。[Solの最終査読](research-round-4/pass/sol-final.md) |
| [05](research-round-4/words/README.md) | 幅20で両固定点の全状態数が独立計算と一致。幅7では初期状態と全遷移の閉包証書を保存し、欠損証書が棄却されることも検査。 | 幅31の両固定点で全到達状態の閉包を認証する。 |
| [06](research-round-4/words/all-joins-results.txt) | 公開語の2切断後の置換・反転と0〜1文字の挿入を全15,459,770,160通り検査し、全件に禁止平方。12個の隣接対の各々に長さ2の像を与える全符号も30文字以内に破れた。 | 両側で累積する文字数を変えられる、別の長さの像や複数回の再接合を調べる。 |
| [07](research-round-4/words/sol-review.md) | ちょうど7ランで相異なる平方数が ⌊n/4⌋+1 以上になる候補をSolが原典と照合し、独立に再計算。強い整数式の否定はZ3・Yices・cvc5でUNSATとなり、cvc5は内部証明を検査した。広義単調な64分岐の算術証書をLeanで検証。各文字の全ラン長が同じ無限部分族では、文字列の個数までLeanで証明した。 | 残るすべての正のラン長について文字列の個数と算術式を接続し、全域算術をカーネルで検証する。 |
| [03](research-round-4/games/README.md) | 二山とも255以下の32,896対を全探索。既知の (3,4) 以外のすべてに第三山の証人があり、最大は (160,232) の2,718。 | 新たな候補はこの三角表の外に限られる。第三山の寸法で打ち切っただけの例には、遠い補完値の可能性が残る。 |
| [09](research-round-4/games/README.md) | 148例を局所交換で修復。追加47例中44例では元の素数辺を全て保てた。75・77・79の初期円には次数障害があることをLeanで証明し、3例ともラベル6と66を先に交換すれば修復できた。 | 剰余を保つラベル交換で次数障害を消せる一般条件を調べる。 |
| [11](research-round-4/games/stanley-next-check.log) | 32,769項を生成。新しい二倍区間の平均被覆度の増分は約1.6167と0.5034。直前の増分を引き継ぐ仮説が破れ、端点から得る一様な下界607/9990は11個の二冪点で成立。 | 格子の配置条件と古い対の遅れて入る像から、任意の二倍区間で共通下界を示せるか調べる。 |
| [12](research-round-4/games/VanEckReturn.lean) | 同一ブロックの連続反復に一度だけ出る文字があれば長さが次項に出る。初出にはその文字が末尾にあることが必要。両命題をLeanで検証。 | 10万項時点の未出値1,594はその強い仮定を満たさず出現した。等距離の二出現の中間に同じ値が入る対を直接評価する。 |
| [13](research-round-4/geometry/13/proof.md) | 高さ3の二枝で到達できるのは7状態。幹に葉1枚を加えた場合には任意葉数で6手の移送がある。 | 元の木から中央へ入る手を含め、追加葉を要しない場合を調べる。 |
| [14](research-round-4/geometry/14/proof.md) | 三端子接合2,400件から得た最短閉路長5の136件すべてに辺ラベルを構成。全増加単純道を独立検査。 | 異なる平面パッチを組み合わせ、今回の構成で扱えない接合部を調べる。 |
| [15](research-round-4/geometry/15/proof.md) | 公表12点・21点例への任意の2点以下の追加、1点の移動では最小差3に達しない。3点追加も11,159配置を検査。 | 3点の任意追加で生じる新旧点間の直線を用いて連続範囲を絞る。 |
| [16](research-round-4/geometry/16/proof.md) | 図4の上半分3,528枚を復元し、面被覆、半回転、切断後の中央帯との連結を確認。 | 横周期4で上下の境界の組を確定し、全体での頂点同一視と6辺の長さを調べる。 |

## 2026-11-26　第3巡で対象15問を一周

問題02ではOpen Math OSの対象プロジェクトで、23接頭辞の全253組を区別し、無条件の下界23をLeanで検証した。公表下界は1,048,576状態。候補1,535,997状態については、ローカルのLeanで1,535,997個の相異なる接頭辞を原典と同じ入力語として構成し、指定した共通接尾辞で完成するとすべて正規入力になることを証明した。全代表を区別する実際の勝敗差だけが、条件付き下界定理の仮定として残る。他の14問はローカルで検証した。01の予想5と08の有限語については引き続き判定を保留している。[02の公表下界と条件](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/gales-nim/)・[01の引き渡し](research-round-1/01-proof/handoff.pdf)・[08の引き渡し](research-round-1/08-proof/finite-bound.pdf)

第3巡で選んだ公式スキルは、継続探索と証明の点検に `siege-workflow`、Leanの形式化に `lean-workflow`、数列照合に `oeis-query`。問題02では既存プロジェクト `2026-math-workshop` のチャットで `/skill lean-workflow` を指定し、完了後に証明・証書・実行ログを一つのZIPにまとめてもらった。[問題02の実行記録](research-round-3/gale/README.md)・[継続探索](https://skills.openmathmodel.org/_versions/siege-workflow/646bc91a2b5bd3762a2de9df1a87b5d87790e9dedcc38495c6ed15631fe94f34/SKILL.md)・[Lean](https://skills.openmathmodel.org/_versions/lean-workflow/3e8c48908208af56662820435b9bde26237c5bcf6ffa2f6566093adeb42b5ae0/SKILL.md)・[OEIS](https://skills.openmathmodel.org/_versions/oeis-query/d21bc3882d2c5eb9cf16fc99347d46e51e3041f3e9e2d1d02e2192aa89a757da/SKILL.md)

| 問題・第3巡の証拠 | 得られた結果 | 残る問い・次の一手 |
|---|---|---|
| [01 六山のCircular Nim](research-round-3/games/01/proof.md) | 総数19の五つの代表から出発し、4代表で奇数総数の必敗局面を無限に構成した。19,200件の有限再帰と任意の山高をこの範囲へ還元する定理をLeanで検証。真の勝敗との対応を示す帰納を[独立査読](research-round-3/games/01/independent-review.md)した。 | 小さい4山の上限を変えたとき、勝敗表に必要な周期と幅を評価する。 |
| [02 Gale’s NimのOS証書](research-round-3/gale/gale-round3-final.zip)・[実入力語のLean証明](research-round-3/gale/encoding/README.md) | OSの最終定理 `Gale.twentythree_states` で23状態を認証。依存公理は標準の3個。ZIPから28モジュールをMacでも再ビルド。1,535,997個の実入力の接頭辞の相異性と、指定接尾辞による完成語の正規性もLeanで証明した。 | 最大山1023までの勝敗計算をLeanで検証し、全代表対のどこで勝敗が分かれるかを接尾辞の表と結ぶ。 |
| [03 Global Fibonacci Nim](research-round-3/games/fibonacci_frontier.py) | $14\le j\le27$ の $(6,6,F_j-8)$ では第三山の全取りだけが勝つ。$6<n\le196410$ の全取り限定点21個のうち、$F_j-8$ 型以外は6個、最大228だった。 | 小さい山からの6通りの手の後の勝敗閾値を $j$ に関する帰納で抑える。 |
| [04 パス付き三山Nim](research-round-3/games/pass_cutoff.py) | 73通りの接尾辞を使う既存の族で、公表下界14,172を超える最小の接頭辞立方体の辺長は83。辺長82で13,953種類、83で14,286種類と二実装が一致した。 | 最大331の山の勝敗表から14,173代表を取り出し、Leanで下界を証明する。 |
| [05 Shuffle square](research-round-3/words-sequences/phase_skips.py) | 各読みで最大2文字飛ばし、対応文字のブロック内の位置が一度も一致しない場合、最大一致長は幅35の置換で23、幅37で12。 | 幅37の長さ13の各区間が強いる位相一致または追加の飛ばしを、二色の読みが同時に満たせるか調べる。 |
| [06 Mäkelä](research-round-3/words-sequences/pair_codes.cpp) | Keränen語の隣接二文字から一文字を出す全531,441符号で、遅くとも15文字目までに半長2以上のアーベル平方が出た。 | 各隣接対に長さ2の像を割り当て、平方が確定した枝を除く。 |
| [07 二進語の平方数](research-round-3/words-sequences/README.md)・[Lean補題](research-round-3/words-sequences/MonotoneRuns.lean) | 二文字それぞれで同一文字の連続区間長が狭義単調な7区間の語に、異なるアーベル平方を少なくとも $\lfloor n/4\rfloor$ 個構成した。個数不等式をLeanで検証した。 | 等長区間を許す弱単調な場合に、重複する因子をまとめて数える。 |
| [08 長いアーベル立方](research-round-3/words-sequences/lift_cubes.py) | 67方向の既知証人の端点を置換後の位置から各128文字まで動かした。31方向では元語で周期13,582〜13,653の立方が得られた。 | 残り36方向で親証人を複数取り、次の置換反復でも延長できるものを探す。 |
| [09 素数円順列](research-round-3/games/09/proof.md) | 平方因子のない奇数 $M>3$ と $k\ge1$ で、$n=2kM+3$ の円順列を構成した。辺 $\{1,3\}$ を除く全辺で $ab-1$ は $2M$ と互いに素。369円で照合した。 | 余分な頂点対が複数あるときの辺の干渉を調べる。全辺の素数性は未解決。 |
| [11 Stanley数列](research-round-3/games/stanley_blocks.py) | $S(0,4)$ の $k=2^j$、$4\le j\le12$ の9点で、各 $k$ 項につき最大64ブロックの端点から欠番の平均被覆度の増分 $\mu_{2k}-\mu_k\ge607/9990$ を保証した。 | 大きな $j$ にも使える端点間隔の一様な上界を求める。 |
| [12 Van Eck数列](research-round-3/words-sequences/discovery_gaps.py) | 最初の5千万項で正数の初出5,918,733件を生成元の出現順位で分類し、1,755,901件はある値の2回目の出現の直後だった。発見順の冒頭50値はOEIS A171897と一致。 | 未出の距離 $d$ が、ある値の隣り合う二つの出現の間隔になる条件を調べる。 |
| [13 Fool’s Solitaire](research-round-3/graphs-geometry/report.md)・[Lean補題](research-round-3/graphs-geometry/StarPair.lean) | 中央辺を一度使い $k$ 駒を残す手順に、葉数 $p\ge2,q\ge1$ の二つの星形枝を加えて $k+p+q-1$ 駒を残せる。追加の3手と終局の独立性をLeanで検査した。 | 高さ3の枝を付けた後も元の盤面を復元できる条件を求める。 |
| [14 Good edge-labeling](research-round-3/graphs-geometry/14-witnesses.tsv)・[検査](research-round-3/graphs-geometry/label14.py) | 辺順を固定していた未判定の17接合全てに良いラベルを与え、二方式で検査した。これで前巡の接合64件がそろった。 | 共有頂点を三つに増やし、平面性と最短閉路長5を保つ接合を検査する。 |
| [15 平衡直線](research-round-3/graphs-geometry/chart15.py) | 12点例・21点例で全点を有限に保つ射影変換を尽くした。無限遠直線の符号型は各49・178通りで、最小の側数差はどちらの例でも最大2。 | 差3に向けて共線関係を変えるか、射影同値でない実現を調べる。 |
| [16 立方体と正四面体](research-round-3/graphs-geometry/lower16.py) | 図4下半分の $1/12$ 格子モデルで、4コピーが底面を1回ずつ覆うことを確認した。斜辺の変位候補 $17/168$ では、切片 $5/8\le a\le13/20$ で切断後も下半分が中央帯につながる。 | 上側の三角波でも貼合せと切断後の連結性を検査し、側面を含む全体の証明につなげる。 |

## 2026-11-26　第2巡で対象15問を一周

再開後、01〜09・11〜16の全問で新しい証拠を得た。問題10は対象外。**04の公表下界14,172に対して107,644状態以上が等級B候補**で、独立したSolが同じ件数を再計算した。Leanでの認証はこれから。01の三山部分ゲームに関する予想5の等級A判定は依頼者の判断で保留、08の長さ3,749の有限語も確認待ち。今回の六山の奇数総数の結果は、01の保留案件とは別の命題である。[04の独立査読](research-round-2/games-sequences/review04.md)・[01の引き渡し](research-round-1/01-proof/handoff.pdf)・[08の引き渡し](research-round-1/08-proof/finite-bound.pdf)

| 問題 | 今回の試行で分かったこと | 残る問い・次の一手 |
|---|---|---|
| [01 六山のCircular Nim](research-round-2/nim-van-eck/report.md) | 石の総数が奇数の必敗局面は、全列挙では19で初めて48件ある。代表の一つ (1,3,1,6,1,7) の必敗性を全域ゲームについてLeanで証明。 | 五つの対称性による代表のどれかを無限族に拡張できるか。 |
| [02 Gale’s Nim](research-round-2/nim-van-eck/report.md) | 20,736局面の表検証は `propext` のみ。Open Math OSで一般理論と5状態の最終定理を再ビルドし、依存公理が標準の3個であることを確認した。 | 1,535,997状態の候補に必要な全接頭辞の正規性と識別を認証する。 |
| [03 Global Fibonacci Nim](research-round-2/games-sequences/report.md) | 新たな45対すべてに補完値があった。等山6ではZeckendorf表現の小さい側七項が同じでも勝ち始める閾値が異なる。 | 第三山を全部取る例が現れる $n=F_j-8$ を調べる。 |
| [04 パス付き三山Nim](research-round-2/games-sequences/review04.md) | 同じ上位8桁に0・1・2桁の共通接尾辞を付けると107,644通りの異なる受理結果を得る。順序を固定し、先頭ゼロを許す公表条件で独立再計算済み。 | 二つの読了状態を区別する接尾辞と勝敗再帰をLeanで結び、まず公表値を超える14,173状態を認証する。 |
| [05 Shuffle square](research-round-2/words/README.md) | 公開された2置換では、連続10文字で置換ブロック内の開始位置が一意に定まる。9文字では両方に反例。 | 証人の二色が頻繁に切り替わる場合に、位相の不一致が続く条件を調べる。 |
| [06 Mäkelä](research-round-2/words/README.md) | Keränen の四文字語から像長1〜3の三文字語への全2,313,441符号で、出力の29文字目までに半長2以上のアーベル平方が現れる。 | より長い像の探索で、既に平方を含む接頭辞を先に除く。 |
| [07 二進語の平方数](research-round-2/words/README.md) | 前回の不足例で異なる平方を19個確認。各区間長を同率で $m$ 倍した全語で、少なくとも $10m-1$ 個を構成した。 | 7区間の長さが任意のとき、重なる因子を二重に数えない下界を作る。 |
| [08 長いアーベル立方](research-round-2/words/README.md) | Dekking固定点の像長 $1\le L\le8$ の全二進一様符号で、周期 $4096L$〜$4108L$ の立方を確認。67証人を別実装で検算。 | 置換を反復するとき境界を動かし、任意の大きな周期まで延ばせるかを調べる。 |
| [09 素数円順列](research-round-2/games-sequences/report.md) | 平方因子のない奇数 $M>3$ の各素因数で5が平方非剰余なら、指定素因数を避ける円を $n\ge2M$ で構成。888円で照合。 | $M=35,n=73$ で単純な挿入は失敗する。基礎円の二辺交換を調べる。全辺の素数性は未解決。 |
| [11 Stanley数列](research-round-2/games-sequences/report.md) | 次項未満の欠番の平均被覆度は $16\le k\le4096$ の全4,081点で倍増時に増えた。より粗い全対数への置換は $k=140$ で破れる。 | 旧対・新対の寄与を分離し、真の被覆度の増加を下から抑える。 |
| [12 Van Eck数列](research-round-2/nim-van-eck/report.md) | 5千万項で、ゼロの直後に初出した正の値は1、2、5だけ。これが生じる条件を二つのゼロが間隔2で続くことと同値と示した。 | ゼロ以外のどの値の再出現が新しい値を作るかを分類する。 |
| [13 Fool’s Solitaire](research-round-2/geometry-graphs/report.md) | 直径7の木13頂点334本・14頂点850本で、中央辺を1回だけ使い $\lceil\alpha/2\rceil+2$ 個以上を残せた。 | 根の同じ枝を複製したとき、接合に必要な占有条件を維持できるか。 |
| [14 Good edge-labeling](research-round-2/geometry-graphs/report.md) | 五角形パッチ二つを接合し、最短閉路長5以上の64件中47件で良い辺ラベルを直接検証。 | 未判定17件はパッチ内部の辺順を固定せず、増加道の条件を解く。 |
| [15 平衡直線](research-round-2/geometry-graphs/report.md) | PinchasiがAlonの12点例に差2の等号を記載。図の直接座標と交点を有理数で再計算し、全36直線の最小差が2と一致。 | Alonの掲載本文は未確認。差3の実配置に向け、共線条件を保つ変形を調べる。 |
| [16 立方体と正四面体](research-round-2/geometry-graphs/report.md) | 原著図4の左右斜辺から別々に得た追加水平変位は約0.1006。候補 $17/168$ と図の解像度内で一致した。 | 境界区間の貼合せと切断後の連結性を確認する。 |

15問の試行に加え、01の六山の証人の形式化、02の一括検証失敗後の分割検証、04の共通接尾辞の追加と独立再計算、08の各方向の直接検算、15の6,300配置の変形探索まで進めた。再開の優先順位は04の下界認証、02の大規模証書。02のOpen Math OSにはCodexのアプリ内ブラウザからアクセスし、5状態の最終ビルドログをCloudから回収した。[02の外部検証状況](research-round-2/nim-van-eck/os-verification/README.md)・[研究計画](RESEARCH_PLAN.md)

## 2026-11-26　問題01のFable再査読を完了。等級A判定は依頼者の判断で保留

Fableの提案に従い、原典の明示表と真の値が食い違う箇所、および五辺で定義した全域ゲームと形式定理の対応を検証した。改訂後の定理と記録を渡した二度目の査読で、Fableは予想5の周期部分への「No」が等級Aに値し、重大な問題は残っていないと判定した。Fableはコードと論理の査読を担当し、原典の取得・再ビルド・独立計算はCodexとSolが担当した。依頼者は再査読後、等級Aの確定を保留した。[査読と対応](research-round-1/01-proof/fable-review.md)・[改訂した1ページ要約](research-round-1/01-proof/handoff.pdf)

- 原典p.18の端24の列は、閾値456の次の457から反復するとされる。456の欠損10と457の欠損0は再現できた。**458で原典の表は2、実際は16。そこから32離れた490の実値は2**。同じ合法手に基づく別々の計算法が、端0～30、右端0～1024の31,775局面で一致した。[11行の照合表・全85値・再現コマンド](research-round-1/01-proof/table-check.md)
- 全域の五辺から構成したSG関数の存在・一意性・総石数上界と検証領域への制限を追加した。全域の任意のSGについて、整数としての欠損の最小正周期は96で、その周期は410で始まり、409では破れる。独立した空のディレクトリで7モジュールを再ビルドし、保存ログとバイト単位で一致した。ログのSHA-256は `67218cae101bea55e585434e93683f25575823d9c428bcf19e329c3f299fe536`。[全域の定理](research-round-1/01-proof/FullGame.lean)・[最小周期の証明](research-round-1/01-proof/ExactPeriod.lean)・[実行ログ](research-round-1/01-proof/build.log)

**並行していた問題02の監査も完了。** 異なる幅の接頭辞を扱う一般補題と、有限証書をカーネルで検証した3状態の例をOpen Math OSから回収した。5状態の例にはネイティブ実行を信頼する公理が1個残る。ローカルの独立Python検算で勝敗表と両証書を再現した。1,535,997状態の大規模計算のLean認証は今後の再開点。問題08は確認待ち。[監査結果と証明・ログ](research-round-1/02-audit/results.md#open-math-osで検証した範囲)

## 2026-11-26　問題01の予想5の周期部分に対する反例（初回引き渡し）

**原典の問いと答え。** Boros・Gurvich・Ho・Makino の §3.3.4、Conjecture 5（著者原稿v2 p.17、表はp.18）は、中央 $x_0=1$、偶数端 $2^{k-1}<x_1<2^k$、$x_2\ge x_1$ のときの欠損について “becomes periodic in $x_2$ with period $2^k$, when $x_2$ is large enough” と予想した。答えは **No**。$x_1=24$ は $16<24<32$ を満たすが、すべての非負整数 $t$ で $x_2=508+96t$ の欠損は2、$x_2+32$ の欠損は6となる。どんな開始点の先にも反例がある。原典の表にも端24について閾値456・周期32とある。欠損は山の合計からGrundy値を引いたもの。十分大きい右端での一般の偶数性と六山全体の分類は今回の反証では決まらない。[1ページの引き渡し](research-round-1/01-proof/handoff.pdf)・[著者原稿の予想5と表](https://arxiv.org/pdf/1504.06926v2#page=17)・[刊行版](https://doi.org/10.1007/s00182-020-00707-3)

**証明と独立検証。** 原稿にあった端24の周期96を出発点に、今回は原典の五種類の合法手から全ての $x_2$ に対する反例をLeanで形式化した。38,400局面について最小除外数（mex）の定義をカーネルで検算し、大きな列での96列平行移動と強帰納法で無限範囲を覆う。独立したSolは原典の予想と着手を比較し、全5モジュールをLean 4.35.0で再ビルドした。主定理2件の依存公理は `propext, Classical.choice, Quot.sound`。Sol自身の直接mex計算は右端508・540・604・636でGrundy値531・559・627・655を与えた。別の既存プログラムも端24の最小加法周期96・開始点410を再現した。[Leanの主定理](research-round-1/01-proof/Counterexample.lean)・[証明の解説](research-round-1/01-proof/README.md)・[再現スクリプト](research-round-1/01-proof/verify.sh)・[ログ](research-round-1/01-proof/build.log)・[独立計算](research-round-1/01-03/check_period.py)・[既存短報](problems/01-circular-nim/period-96-short-note.md)

**既知の結果から3行で導けるか。** 独立SolはBeidemanらの偶数端の制約（補題13）、Askgaardの加法周期の存在定理と上界、同じ五辺のゲームを扱うBorosらの後続論文を照合した。いずれも端24の周期32の破れを決める値を含まず、新たな有限検算を必要とした。11月26日、原題・予想番号に加えて `extended proper Nim`、`auxiliary Nim`、`period 32`、`period 96` を軸に文献と引用を調べた。調査範囲では同じ反証の既報を確認できていない。[先行研究の調査記録](research-round-1/01-03/results.md)・[Beidemanら](https://math.colgate.edu/~integers/ug4/ug4.pdf)・[Askgaard](https://math.colgate.edu/~integers/vg3/vg3.pdf)・[Borosら 2023 p.4](https://math.colgate.edu/~integers/xg7/xg7.pdf#page=4)

**次の一手。** 依頼者が原典の周期部分と反証の対応を確認する。08は先の指示どおり保留。02ではC++の独立計算で1,535,997状態の下界候補を再現し、区別に使った局面を $3\le a<b<c<d<1024$ に限定しても同じ数を得た。Open Math OSには進行中の接頭辞識別の証明を続けてもらう。全数値のLean認証は残る。12の平方根下界の係数 $\sqrt2$ は独立査読で既知の零の無限出現と漸化式からの帰結と判定した。[02の独立計算](research-round-1/02-audit/results.md)・[12の証明](research-round-1/04-09-11-12/van-eck-limsup-idea.md)

## 2026-11-26　問題08を検証待ちとして問題02へ

依頼者の指示により、08の人による原典照合は保留し、02の研究を再開した。02では公開短報の1,048,576状態と手元の候補1,535,997状態に対する入力規約・勝敗・識別証明を照合する。以前のOpen Math OS監査は入力条件の照合までで、数値全体のLean形式化は未完。元のチャットで識別補題と直接検査できる小例の形式化を依頼した。[02の計算](research-round-1/01-03/results.md)・[Open Math OSの02監査](research-round-1/02-audit/results.md)

## 2026-11-26　問題08で等級B候補を引き渡し

**判定待ちの主張**　二文字の有限語で、共通ブロック長が3以上のアーベル立方を一つも含まないものが長さ3,749まで存在する。原著で示された存在下界2,500から1,249文字の改善。長さ3,749の語と形式化はこのGoalを開始した時点で作業ツリーにあった。今回行ったのは、原典対応の確認、証明の再現、独立査読、後続文献の調査である。[1ページの引き渡し](research-round-1/08-proof/finite-bound.pdf)・[研究計画](RESEARCH_PLAN.md)

| 照合する項目 | 原著 | 確認した主張 |
|---|---|---|
| 対象 | 二つの文字からなる語。Question 3直後の一文は有限の例を報告する。 | 明示した3,749文字の有限語。Leanの型は `Fin 3749 → Bool`。 |
| 禁止条件 | ある位置から連続する等長の3ブロックで、文字ごとの個数が一致し、各ブロックの長さが3以上。 | 全自然数の開始位置s・共通長pについて、3≤pかつs+3p≤3,749なら3ブロックのbの個数は全て等しくならない。等長の二進語ではaの個数もこれで決まる。 |
| 公表値との比較 | “For p = 3, we found a word of length 2,500.” | 2,500 → **3,749**。有限語の存在を保証する下界。最大長と無限語の存在は未確定。 |

出典は M. Rao・M. Rosenfeld, *Avoidability of long k-abelian repetitions*, Mathematics of Computation 85 (2016), 3051–3060。引用は掲載版 §3 Question 3直後、印刷p.3053（HAL収録PDFの第4頁）。同じ箇所を会議稿、arXiv版、著者の博士論文でも確認した。[掲載版の該当頁](https://hal.science/lirmm-04659496v1/file/Rao2016.pdf#page=4)・[2014年会議稿 §3](https://jm2014.sciencesconf.org/44432/Rao_Rosenfeld_JM2014.pdf#page=3)・[arXiv版 §3](https://arxiv.org/pdf/1507.02581#page=5)・[博士論文 Problem 3.6](https://www.lirmm.fr/~mrosenfeld/Thesis.pdf#page=54)

### 証明と独立査読

- ファイルはaとbからなる3,749文字と末尾LF。bは1,872文字。先頭を第0ビット、bを1としたLeanの整数リテラルと全位置で一致する。語本体のSHA-256は `7db47121a2cae5ea53b126500929c749fa351721082d28938a4fad8b84466147`。[語の全文](research-round-1/05-08/08-word-3749.txt)・[構成の再現手順](research-round-1/05-08/README.md)
- 3≤p≤1,249 で各開始位置 0≤s≤3,749−3p を検査した。対象は Σ(3,750−3p) = 2,334,384 組。末尾ちょうどで終わる因子も含む。独立のSol（gpt-6.2-sol、元のチャット履歴なし）が保存語の各区間を直接数え、違反0を確認した。別の検算では整数の接頭和の差を比較して同じ結果を得た。[保存済みの直接計数コード](research-round-1/05-08/verify_08.py)
- ルートで `sh research-round-1/08-proof/verify.sh` をLean 4.35.0で再実行し終了コード0。空の一時ビルド先で得た出力は既存ログとバイト単位で一致した（ログのSHA-256は `0d8aa99efd169c29fdb3ffab017763fc166aacc9c9343ea0dfe31a37441439ff`）。Solも同じ証明を再ビルドした。`Cube.binary_word_of_length_3749` は証人を伴う存在定理。カーネル検査 `decide +kernel` と、個数が一致すれば8ビットの符号も一致するという含意を使う。256以上の個数にも同じ含意が成り立つ。依存公理は `propext, Classical.choice, Quot.sound`。[検証コマンド](research-round-1/08-proof/verify.sh)・[全範囲を覆う証明](research-round-1/08-proof/Cube.lean)・[形式定理](research-round-1/08-proof/Witness.lean)・[実行ログ](research-round-1/08-proof/build.log)
- **Solに尋ねた問い**　既知結果から3行以内でこの存在を導けるか。調べた原著・後続文献・既知の構成から導く経路は見つからなかった。三文字の平方回避はアルファベットと回避対象が異なる。k≥2のk-アーベル同値を避けても、文字数だけが一致する通常の立方は残り得る。二進アーベル4乗回避の公開構成の接頭辞には、位置10に `010 | 001 | 100` という周期3のアーベル立方がある。初出の判定は調査した範囲に限る。[三文字の回避結果](https://arxiv.org/pdf/1511.05875)・[二進アーベル4乗回避の構成](https://arxiv.org/pdf/2111.07857#page=6)

### 既報調査と再開点

2026-11-26に `"abelian cubes" "period at least 3"`、`"long abelian cubes" "binary" Rao Rosenfeld`、`"abelian cubes" "3749"`、`"cubes abéliens" "mots binaires"`、OEISの `abelian cubes` を検索。原著の被引用文献18件の書誌、Rosenfeldの博士論文、Fici–Puzyninaのサーベイ、関連する2026年11月の加法立方の論文も照合した。調査範囲では同条件で3,749文字以上の公表例を特定できなかった。OEIS A305595は三文字の循環語、11月の二論文は三文字以上の加法立方回避を扱う。世界記録・最適値は未確認。[被引用一覧](https://api.openalex.org/works?filter=cites:W2963924785)・[サーベイ §5.1 Problem 21](https://arxiv.org/html/2207.09937v2#S5.SS1)・[OEIS A305595](https://oeis.org/A305595)・[11月13日稿](https://arxiv.org/abs/2611.17999)・[11月20日稿](https://arxiv.org/abs/2611.27519)

Open Math OSの既存の問題08査読も確認した。扱っていたのは特定の二文字射から作る無限語の障害で、今回の有限語の長さについての査読とは独立の内容だった。そのチャットは完了済みで、今回のために新たに実行したOSジョブはない。

**08の次の動作**　依頼者から原典との対応の確認結果を受け取る。同条件のより強い既報や定理との不一致が指摘されたら、その箇所を再検証する。回答を待つ間は02などの研究を続ける。

他の問題の初回探索は引き継ぎ済み。証拠は [01〜03](research-round-1/01-03/results.md)、[04の勝敗マスク](research-round-1/04-09-11-12/pass_masks.py)、[05〜08](research-round-1/05-08/README.md)、[09の円順列](research-round-1/04-09-11-12/prime_flow.md)、[11・12の数列](research-round-1/04-09-11-12/sequences-results.txt)、[13〜16](research-round-1/13-16/results.md) にある。今回は08が検証を通ったため、ラウンド境界を待たずに引き渡した。
