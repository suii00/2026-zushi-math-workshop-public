# 第35巡　何をどう検算したか

2027年1月1日。[索引](README.md)・[評価](Review.md)。リポジトリ直下から実行する。環境は Python 3.12.16、Apple Clang 21 の C++20、Lean 4.37.0-rc1。アサーションを有効にし、コンパイル先を一時ディレクトリに置く。[追試前の注意](../SECURITY.md#追試を始める前に)も参照。各証明の末尾にコマンド、入力条件、期待する出力を記した。

## 指定根の費用

|対象|照合内容|範囲|
|---|---|---|
|[全根の $2d\le z\le\tau$](cover/All.md)|2,524,746 出力、根は奇閉路 292,928 件と他 278,100 件。逆順と二局の全組合せ、未定義動作検査も一致|二通りの切り方を同じ三表で保持。入口と切断規則は別検査、腕の復元の 304 例は標本|
|[被覆数と等号の根](root/Four.md)|根の型で 785 表と 5,613 結合。指定辺で 24,964、隣点で 6,360 結合|六点まで原規則から別検算。Lean は算術のみ|
|[指定した入口](cover/Entry.md)・[一成分](cover/Component.md)|74,347、51,797 出力。後者は八点まで 2,951 通りを別検査|前者だけでは入口が全て奇閉路にある場合が残る|
|[奇閉路に必ず入る点](cover/Forced.md)|入口を単点にする場合 106,697 出力。八点以下で隣接二点の回避 2,014 通り、得点 2,072 根|残部が空でなければ $2d<\tau$。残部内の根では二局の和まで強めていない|
|[七点以上で $4d+3\le n$](root/Three.md)|36,102 出力。4,761 組から六組に絞り、葉の同時等号の分類を使う|三例と二枝の 4,162 通りを別検査。Lean は算術のみ|
|[葉根](root/Leaf.md)・[複数成分](root/Additive.md)|葉の最後の接点 315,088 結合。複数成分は 75,251、71,202、60,654 出力|直接検査は葉で七点まで、複数成分で八点まで|
|[各成分の接点](root/Contacts.md)|成分の結合 13,928 件、途中表 1,968 件。最後の二成分 902 件、非葉の検査 205 件|別に 275 盤で延べ 9,150 通りの接点と処理順を検査。奇数の成分に条件を付けた分類|
|[根と隣点を共有する葉](root/ExtraLeaves.md)|黒点数の和が六の二枝 47 組から三組。七点で 1,504 通り、二局同時に二駒以下は零|$2d=\tau\ge8$ の場合。表の拡張なしの出力は従来通り|
|[一方の枝からだけ全駒を数える](root/OneArm.md)|二つの下界を小盤 1,032 通りで照合し、大きい方が 72 通りで等号|二枝の表を再使用。白点集合を除いた後に仮定がある|
|[被覆数十三](cover/Thirteen.md)|縮小した二十四点で 1,157,579、二十五点で 835,396 回の生成。逆順と未定義動作の検査でも一致|元の点数に上限はない。帰着には手証明を使う|
|[奇閉路と根の位置](cover/OneCycle.md)|327,881 件の結合。二語を組み合わせる全候補を使う場合とも照合|奇閉路をいくら長くしてもよい。入口の仮定あり|
|[黒黒の組の固定](cover/WhitePairs.md)と[一閉路の全根](cover/OneCycleAll.md)|分解は六点まで照合、一閉路は 783,952 件|前者は手証明、後者は計算機援用|
|[任意本の奇閉路](cover/EqualGap.md)と[特別な組も使う場合](cover/OddCycleGap.md)|938,884 件と 805,164 件。後者では切り方を内点 4,800 組、端点 96 組で別に判定|最後の規則の全直積を検査。長さ・本数に上限なし|
|[一組](cover/OnePair.md)と[一組と奇閉路](cover/OnePairCycles.md)|306,316 件と 2,154,765 件。通常・逆順全候補・未定義動作検査で一致|後者の根は奇閉路 205,076 件、ほか 278,298 件|
|[二組](cover/TwoPairs.md)、[本数無制限](cover/Saturation.md)、[単点も含む](cover/Half.md)|順に 375,262、420,178、523,773 出力。根 85,143、92,698、119,962 件|四角形の規則を五点上の跳躍から再構成。逆順全候補と未定義動作を検査|
|[減点を省く条件](cover/Protected.md)と[一般化の限界](matching/RepairCost.md)|972,693 件の結合。後者は十四点で原規則の最少費用も照合|補修手数は三組まで短い全手順を検査。百組の構成を再生|
|[七組の補正](matching/Credit.md)|23,446,247 件、根の生成 3,203,444 件。D と U の和の不足なし|特別な組に白への辺を一本残す。未使用の組の下界も表に持つ|
|[追加辺の星](matching/Star.md)|1,948,225 件の結合。逆順と未定義動作の検査も実施|全生成規則で閉じる。指定点を増やす強い課金条件も別に検査|
|[黒三点の間の辺](matching/Triples.md)|58,431,780 件の生成|一成分に残す一駒を補修費から引く|
|[白黒間が森](counter/Branches.md)・[白い隣点が三つ以上の黒点](counter/HighBranches.md)|16,573,345、24,535,948 結合。後者は九点以下で 2,624 盤・23,222 根を別検査|任意の黒黒辺を許す。白黒辺を追加できるかは木で判定|
|[白い隣点が二つの黒点一つにも追加](counter/OneMore.md)|80,770,051 結合。出発点と最終段階 20,742,180 件。十点以下で延べ 30,457 根|木で指定点まで二十八辺以内。木の大きさに制限はない|
|[根ごとに木と指定点を選ぶ](counter/Choice.md)|白黒間の 1,037 通り、木 9,294 本、延べ 6,970 根。二つの極小集合がある十点も検査|最短距離の式は手証明。根の位置に条件がある|
|[黒十六点までの距離制限の除去](counter/Route.md)|道の手順 1,160 通り、末端の接続 152 通り|道の外の黒が高々一点の場合を使う。全域木の条件は残る|
|[交互の閉じた歩道](counter/Walk.md)|252 列で 3,798 初期穴と歩道上の 2,268 根。別に六十二点の例|手証明。白点の再訪を含む|
|[目標の外の一辺](counter/OneEdge.md)|5,685 盤で 39,147 初期穴。別に交互閉路 28 通りと橋や平行辺など 77 通り|通常跳躍を前向きに全探索。線形時間の判定を使える場合は三通りで比較|
|[九点の枝](matching/NineSpokes.md)と[複数の付け先](matching/PairedSpokes.md)|512 配置で各一手の不等式、92 独立配置の下界。新根への移動 56 条件|役の割当ては二種類の組が道と偶閉路を作ることによる|
|[マッチング数十以下](counter/LowMatching.md)|[記録](counter/low.txt)の二十四行の式数を別計数。元の規則の最短路も二点から六点まで調べた|木の外の辺を戻す手順は証明に含めた|
|[二十四点で $t=0$](counter/Equal.md)|[6,799,233,794,323 式](counter/equal.txt)、1,451 形、13,403 区間|$\tau=\nu=10,11,12$|
|[二十四点で $t=r>0$](counter/Cycles.md)|[1,204,385,926,548 式](counter/cycles.txt)、74 形、523 区間|$(\tau,\nu)=(12,11),(11,10),(12,10)$|
|[二十四点で $t>r$](counter/Surplus.md)|[2,810,478,207,910 式](counter/surplus.txt)、26,215 形、283,457 区間|同じ三組で $r=0$、および $(12,10)$ で $r=1$|
|[区間の切り直し](counter/Intervals.md)|通常順 297,383 区間、逆順 294,739 区間|二十四点の同じ 27,740 形を覆う|
|[二十六点](counter/TwentySix.md)|[1,485 形、13,308 区間](counter/26.txt)|三通り、逆順 13,350 区間|
|[二十七点](counter/TwentySeven.md)|[閉路](counter/cycles27.txt)と[残り](counter/surplus27.txt)を合わせ 6,215 形、69,745 区間|九通り、910,106,538 配置|

二十四点の三つの $t,r$ の場合は通常版と、同期規則を逆順にした未定義動作検査版を照合した。生成式の個数を別の計算で照合した。実際の盤には同じものをいくつもの式で表す重複がある。式の検査で不足したときだけ代表の形を作って追加辺の区間に分ける。区間の件数を全ての根付きグラフの個数と解釈することはできない。

~~~sh
python3.12 -B research-round-34/counter/audit_23.py < research-round-34/counter/23.txt
python3.12 -B research-round-35/counter/small.py
for stage in low equal cycles surplus
do
    python3.12 -B "research-round-35/counter/count_$stage.py" < "research-round-35/counter/$stage.txt"
done
p=research-round-35/counter
python3.12 -B "$p/count_surplus.py" 26 < "$p/26.txt"
python3.12 -B "$p/count_cycles.py" 27 < "$p/cycles27.txt"
python3.12 -B "$p/count_surplus.py" 27 < "$p/surplus27.txt"
python3.12 -B research-round-35/cover/check_white_pairs.py
python3.12 -B research-round-35/cover/check_cycle_routes.py --all
python3.12 -B research-round-35/cover/check_component_small.py
python3.12 -B research-round-35/cover/check_forced.py
python3.12 -B research-round-35/counter/check_branches_small.py
python3.12 -B research-round-35/counter/check_high_small.py
python3.12 -B research-round-35/counter/check_one_more.py
python3.12 -B research-round-35/counter/check_choice.py
python3.12 -B research-round-35/counter/check_route.py
python3.12 -B research-round-35/counter/check_walk.py
python3.12 -B research-round-35/counter/check_one_edge.py
python3.12 -B research-round-35/cover/check_protected.py
python3.12 -B research-round-35/matching/check_repair_cost.py
~~~

最初の行は旧記録 1,024 区画と根付き木 268,282,855 本の再集計である。二十三点の探索自体は再実行していない。二行目は根を零に固定し、二点から六点の連結標識盤をそれぞれ 1、4、38、728、26,704 件調べる。ループとその後の三行は記録を読む。C++20 で記録自体を作り直す手順は表の左欄からたどれる。

## 二局の評価と整数計算

~~~sh
python3.12 -B research-round-35/root/check_four.py
python3.12 -B research-round-35/root/check_leaf.py
python3.12 -B research-round-35/root/check_three.py
python3.12 -B research-round-35/root/check_contacts.py
python3.12 -B research-round-35/root/check_extra_leaves.py
python3.12 -B research-round-35/root/check_one_arm.py
python3.12 -B research-round-35/root/check_additive.py
python3.12 -B research-round-35/root/check_insertions.py
python3.12 -B research-round-35/root/check_bridge_leaves.py
python3.12 -B research-round-35/root/check_compose.py
python3.12 -B research-round-35/root/check_adjacent.py
python3.12 -B research-round-35/matching/check_spokes.py
python3.12 -B research-round-35/matching/check_spoke_transfer.py
python3.12 -B research-round-35/root/check_seven_both.py
python3.12 -B research-round-35/root/check_nine_both.py
python3.12 -B research-round-35/root/check_eleven_both.py
python3.12 -B research-round-35/root/check_long_ears.py
python3.12 -B research-round-35/root/check_five_both.py
python3.12 -B research-round-35/root/check_triangle.py
python3.12 -B research-round-35/root/check_two_triangles.py
~~~

* [挿入](root/Insertions.md)、[橋](root/BridgeLeaves.md)、[合成](root/Compose.md)は局所手順を順に 18、48、4 件再生した。小盤で 300 盤 2,988 根、6 盤 77 根、8 盤 128 根を O で全探索した。一般証明にこの有限検査は必要ない。 [隣り合う接点](root/Adjacent.md)は 12 手順と 3,562 盤 31,950 根を照合した。
* [七点](root/SevenBoth.md)、[九点](root/NineBoth.md)の加点には有限検査を使う。外部の 777,047 結合、根 425,391 件に不足なし。七点全体を使う場合は 13 形で 3,407,872 件を扱った。九点では七点への 44 形を経て、入口を区別した 70 形中 66 形の 516,249 件を直接検査した。
* [十一点](root/ElevenBoth.md)から[長い耳](root/LongEars.md)へ移り、[五点](root/FiveBoth.md)を加えた表で 778,311 件、根 425,717 件を検査した。[対応三角形](root/Triangle.md)は 710,702 件、[二つの三角形](root/TwoTriangles.md)は 201,684 件の役割を調べた。後二者は異なる評価に使う。

~~~sh
cd lean/edge-loss
lake env lean -DwarningAsError=true ../../research-round-34/root/AnyBound.lean
lake env lean -DwarningAsError=true ../../research-round-34/root/PerfectParts.lean
lake env lean -DwarningAsError=true ../../research-round-35/root/Compose.lean
lake env lean -DwarningAsError=true ../../research-round-35/root/CliqueBound.lean
lake env lean -DwarningAsError=true ../../research-round-35/matching/Credit.lean
lake env lean -DwarningAsError=true ../../research-round-35/cover/Width.lean
lake env lean -DwarningAsError=true ../../research-round-35/cover/Half.lean
lake env lean -DwarningAsError=true ../../research-round-35/root/Four.lean
lake env lean -DwarningAsError=true ../../research-round-35/root/Three.lean
lake env lean -DwarningAsError=true ../../research-round-35/root/OneArm.lean
~~~

順に二、二、四、四、四、七、五、四、三、二定理を確認した。未証明項はなく、依存公理は propext、Classical.choice、Quot.sound 以内である。前提となる盤上の手順と有限表の閉性は Lean の対象外である。Compose の最後の二定理では、係数を強める仮定を置いている。この仮定はその後の全盤の定理で満たされた。

## 通常の直線文法

~~~sh
python3.12 -B research-round-35/grammar/check_profile.py
python3.12 -B research-round-35/grammar/check_decay.py
python3.12 -B research-round-35/grammar/check_exact.py
python3.12 -B research-round-35/grammar/check_tolerance.py
python3.12 -B research-round-35/grammar/check_ratio_band.py
~~~

[分割・反復・復号](grammar/Review.md)では分割 22,164 件、冪の構成 8,240 件、符号の復号 52,560 件を照合した。[減少する密度](grammar/Decay.md)では直接 5,325 語と符号化例九件、[実際の文字数と短い窓](grammar/Exact.md)では上界側 142,416 語、下界側 23,030 件を調べた。これらは反例探索と実装上の整合性の確認である。次数と構成時間、記憶量の根拠は本文の論証である。

[子長差の許容幅](grammar/Tolerance.md)では候補集合 66,263 件、断片の抽出 61,008 件、三種類の幅での格子と位相を調べた。[一様な上界](grammar/RatioBand.md)では目標指数 25,216 件、加算 643,215 件、連続する区画 834,160 件などを検査した。
