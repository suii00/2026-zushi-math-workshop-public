# 第34巡の追試と検証範囲

2027年1月1日。[結論の索引](README.md)・[主張の評価](Review.md)。リポジトリ直下から実行する。確認環境は Python 3.12.16、Apple Clang 21 の C++20、Lean 4.37.0-rc1。Python の最適化や C++ の NDEBUG でアサーションを外さない。外部コマンドを呼ぶスクリプトは生成元、出力先、依存先も読んでから使う。[追試前の注意](../SECURITY.md#追試を始める前に)を参照。

## 1　全盤に使った証明

|段階|必要な根拠|確認できる範囲|
|---|---|---|
|指定辺での二局|[一穴](paired/Single.md) → [多穴](paired/Several.md) → [帰納の完結](paired/Return.md) → [近傍数](paired/Delta.md)|任意の指定辺での三つの和は手証明。小盤検査は反例探索用。|
|第一の上界|[成分の選択](root/Charges.md)・[交互路](root/Exchange.md) → [取り出し](counter/Attached.md) → [補修](counter/Port.md) → [対応先の五点](paired/FanPort.md)|目標上の終駒と、数えない点の補修。自由な成分と対応先の成分を別々に数える。|
|第二の上界|[対応辺の向き](../research-round-33/pairs/Arms.md) → [群の結合](paired/Fan.md) → [非完全五点](root/AllFive.md)と[任意接点](root/AnyPorts.md)|三点は完全。七点以上は七点・九点の核へ切り出す証明が必要。全ての点数の盤を列挙する検査ではない。|
|合成|[奇閉路](../research-round-32/matching/Odd.md)・[二局の損失](root/AnyBound.md) → [完全マッチングを持つ成分](root/PerfectParts.md)|$34d+10+p\le9n$。Lean の対象は整数の不等式である。|
|被覆数の制約|[被覆数九](root/NineCover.md) → [被覆数十一](root/ElevenCover.md)|元の点数には制限なし。余る葉の除去、復元と木の生成の完全性は手証明。|

新しい局所検査の入口は次の通り。全依存先の再計算には各稿の手順を併用する。

~~~sh
python3.12 -B research-round-34/root/check_any_ports.py
python3.12 -B research-round-34/root/check_eleven_cover.py
~~~

最初の検査は七点の開いた核 49 種で、単独の切り方の局所的不成功が 21,535 通りある。元の部分が一点なら全ての切り方を試しても 65 通り残り、九点を使って解消する。末尾は「verified all splits and the nine vertices」。二つ目の検査では偶数側 4,396,977 件、奇数側 953,952 件の生成で下界を確認する。被覆数九の検査は[前稿第5節](root/NineCover.md#5再現と範囲)に別掲した。片方だけを実行しても全ての被覆数の検査にはならない。

## 2　保存した全件集計と独立標本

~~~sh
python3.12 -B research-round-34/counter/audit_22.py < research-round-34/counter/22.txt
python3.12 -B research-round-34/counter/audit_23.py < research-round-34/counter/23.txt
~~~

各出力の末尾は次の通り。

~~~
verified 128 97055181 104873834 35790056 13 267985421 402520920879
verified 1024 268282855 306936989 98835739 22 947359912 3963330171112
~~~

分割の欠落や重複、木の総数、マッチング数ごとの分布に照らした整合性を再確認できる。探索を再実行するには[二十二点](counter/TwentyTwo.md)と[二十三点](counter/TwentyThree.md)のコンパイル、分割、集計手順を用いる。二十三点の番号 262 と 487 では UC も使える設定で成功を確認した。最小手数の一覧や各入力の達成手順を保存した形式ではない。

[別の順序と辺の二分による標本検査](root/Sample.md)では、根を回避できるか、マッチング数がいくつかによる候補除外を使わず、未定義動作検査を有効にした。

|点数|調べた根付き木|根付き木の総数|延べ訪問数|
|---:|---:|---:|---:|
|22|5,924|97,055,181|138,022,392|
|23|16,375|268,282,855|1,191,204,575|
|24|11,349|743,724,984|3,082,020,329|

一本の木ごとに候補となる辺の追加を区間で扱う。全件検査の独立な全再計算は行っていない。二十四点は一定間隔で取った標本であり、反例の頻度に対する推定はできない。

## 3　Lean の検証

~~~sh
(
    set -e
    cd lean/edge-loss
    for f in ../../research-round-34/counter/*.lean ../../research-round-34/root/*.lean
    do
        lake env lean -DwarningAsError=true "$f"
    done
)
~~~

今回の十三ファイルを一巡してエラー・警告なし。三十七の依存公理の表示は全て propext、Classical.choice、Quot.sound だけで、未証明項なし。グラフの分解、手順の存在、C++ の表の内容、文法の定理はこの検証の仮定または対象外である。

## 4　通常文法と子長制約

~~~sh
python3.12 -B research-round-34/grammar/check_slp.py
python3.12 -B research-round-34/grammar/check_difference.py
python3.12 -B research-round-34/grammar/check_layers.py
~~~

[通常文法の出力](grammar/Verify.md)には小入力、端の例、固定文字数の符号と復号を含む。[子長差](grammar/Difference.md)は被覆 60,856 件と位相 15 件、二つの長い語の格子を照合した。[線形時間構成](grammar/Linear.md)では二文字列 16,368 語と長い入力 24 設定で写像を直接照合した。いずれも、時間計算量や最悪次数の根拠は本文の証明にある。高速実装の性能評価は行っていない。

## 5　検査器・表・ログから本文を引く

左は仮定や手順が読める主な資料、右は対応するファイル。複数の稿から使うものは一か所に載せる。ヘッダや呼び出される側のコードも含む。

### 指定根と成分の取り出し

|本文|検査器・資料|
|---|---|
|[AllFive](root/AllFive.md)|[check_all_five.py](root/check_all_five.py)|
|[AnyBound](root/AnyBound.md)|[AnyBound.lean](root/AnyBound.lean)|
|[AnyPorts](root/AnyPorts.md)|[check_any_ports.py](root/check_any_ports.py)|
|[Charges](root/Charges.md)|[Charges.lean](root/Charges.lean)|
|[Combined](root/Combined.md)|[Combined.lean](root/Combined.lean)|
|[ElevenCover](root/ElevenCover.md)|[check_eleven_cover.py](root/check_eleven_cover.py)|
|[Exchange](root/Exchange.md)|[Exchange.lean](root/Exchange.lean)、[check_exchange.py](root/check_exchange.py)、[check_exits.py](root/check_exits.py)|
|[Five](root/Five.md)|[Five.lean](root/Five.lean)、[check_five.py](root/check_five.py)|
|[FiveContacts](root/FiveContacts.md)|[FiveContacts.lean](root/FiveContacts.lean)|
|[MarkedPort](root/MarkedPort.md)|[MarkedPort.lean](root/MarkedPort.lean)、[check_mark.py](root/check_mark.py)、[check_mark_seven.py](root/check_mark_seven.py)|
|[Nine](root/Nine.md)|[check_nine.cpp](root/check_nine.cpp)|
|[NineCover](root/NineCover.md)|[check_nine_cover.cpp](root/check_nine_cover.cpp)|
|[PerfectParts](root/PerfectParts.md)|[PerfectParts.lean](root/PerfectParts.lean)|
|[Rings](root/Rings.md)|[check_rings.cpp](root/check_rings.cpp)|
|[Sample](root/Sample.md)|[check_sample.cpp](root/check_sample.cpp)|
|[Seven](root/Seven.md)|[check_seven.py](root/check_seven.py)|
|[Share](root/Share.md)|[check_share.cpp](root/check_share.cpp)|
|[Six](root/Six.md)|[check_six.cpp](root/check_six.cpp)、[check_six.py](root/check_six.py)|
|[SixContacts](root/SixContacts.md)|[SixContacts.lean](root/SixContacts.lean)|
|[SmallBox](root/SmallBox.md)|[SmallBox.lean](root/SmallBox.lean)、[check_small_box.py](root/check_small_box.py)|
|[Subdivide](root/Subdivide.md)|[check_subdivide.py](root/check_subdivide.py)|
|[TwoContacts](root/TwoContacts.md)|[TwoContacts.lean](root/TwoContacts.lean)、[check_two_contacts.py](root/check_two_contacts.py)|
|[White](root/White.md)|[check_white_bound.py](root/check_white_bound.py)|
|[WhiteExample](root/WhiteExample.md)|[check_white.py](root/check_white.py)|

### 二局の和と奇成分

|本文|検査器・資料|
|---|---|
|[BoxMark](paired/BoxMark.md)|[check_box_cases.py](paired/check_box_cases.py)、[check_box_mark.py](paired/check_box_mark.py)|
|[Fan](paired/Fan.md)|[check_fan.cpp](paired/check_fan.cpp)、[check_fan.py](paired/check_fan.py)|
|[FanB](paired/FanB.md)|[check_fan_b.py](paired/check_fan_b.py)|
|[FanPort](paired/FanPort.md)|[check_fan_port.cpp](paired/check_fan_port.cpp)、[check_fan_port.py](paired/check_fan_port.py)|
|[FiveFan](paired/FiveFan.md)|[check_five_fan.py](paired/check_five_fan.py)|
|[Holes](paired/Holes.md)|[check_delta.py](paired/check_delta.py)|
|[Inner](paired/Inner.md)|[check_inner.py](paired/check_inner.py)|
|[OddPath](paired/OddPath.md)|[check_odd_path.cpp](paired/check_odd_path.cpp)、[check_odd_path.py](paired/check_odd_path.py)|
|[PairedCore](paired/PairedCore.md)|[check_paired_core.py](paired/check_paired_core.py)|
|[Quad](paired/Quad.md)|[check_quad.py](paired/check_quad.py)|
|[SignedCheck](paired/SignedCheck.md)|[check_signed.py](paired/check_signed.py)|
|[Sync](paired/Sync.md)|[check_sync.cpp](paired/check_sync.cpp)、[check_sync.py](paired/check_sync.py)|
|[SyncB](paired/SyncB.md)|[check_sync_b.py](paired/check_sync_b.py)|
|[TwoTrials](paired/TwoTrials.md)|[check_two_trials.py](paired/check_two_trials.py)|
|[Weighted](paired/Weighted.md)|[check_weighted.py](paired/check_weighted.py)|

### 反例探索・全件集計・終点の補修

|本文|検査器・資料|
|---|---|
|[Attached](counter/Attached.md)|[Attached.lean](counter/Attached.lean)、[check_attached.py](counter/check_attached.py)|
|[CactusGap](counter/CactusGap.md)|[check_cactus_gap.cpp](counter/check_cactus_gap.cpp)|
|[Cost](counter/Cost.md)|[check_cost.cpp](counter/check_cost.cpp)|
|[Cycles](counter/Cycles.md)|[check_cycles.py](counter/check_cycles.py)|
|[Fans](counter/Fans.md)|[check_fans.cpp](counter/check_fans.cpp)|
|[Partial](counter/Partial.md)|[check_partial.py](counter/check_partial.py)|
|[Port](counter/Port.md)|[Port.lean](counter/Port.lean)、[check_port.py](counter/check_port.py)|
|[Surrender](counter/Surrender.md)|[check_surrender.py](counter/check_surrender.py)|
|[Tenths](counter/Tenths.md)|[check_tenths.py](counter/check_tenths.py)|
|[Third](counter/Third.md)|[check_third.py](counter/check_third.py)|
|[Three](counter/Three.md)|[check_three.py](counter/check_three.py)|
|[TwentyThree](counter/TwentyThree.md)|[23.txt](counter/23.txt)、[audit_23.py](counter/audit_23.py)、[check_23.cpp](counter/check_23.cpp)|
|[TwentyTwo](counter/TwentyTwo.md)|[22.txt](counter/22.txt)、[audit_22.py](counter/audit_22.py)、[check_22.cpp](counter/check_22.cpp)|
|[ZExtensions](counter/ZExtensions.md)|[check_z_extensions.py](counter/check_z_extensions.py)|

### マッチングと五倍評価

|本文|検査器・資料|
|---|---|
|[Arms](matching/Arms.md)|[check_arms.py](matching/check_arms.py)|
|[Bouquet](matching/Bouquet.md)|[check_bouquet.cpp](matching/check_bouquet.cpp)、[check_bouquet.py](matching/check_bouquet.py)|
|[Branches](matching/Branches.md)|[check_branches.py](matching/check_branches.py)|
|[External](matching/External.md)|[check_external.cpp](matching/check_external.cpp)、[check_external_small.py](matching/check_external_small.py)|
|[Fixed](matching/Fixed.md)|[check_fixed.cpp](matching/check_fixed.cpp)、[forest_tables.hpp](matching/forest_tables.hpp)|
|[Forest](matching/Forest.md)|[check_forest.cpp](matching/check_forest.cpp)、[check_forest_small.py](matching/check_forest_small.py)|
|[Graft](matching/Graft.md)|[check_graft.py](matching/check_graft.py)|
|[Half](matching/Half.md)|[check_half.py](matching/check_half.py)|
|[Hub](matching/Hub.md)|[check_hub.cpp](matching/check_hub.cpp)、[check_hub.py](matching/check_hub.py)|
|[Interiors](matching/Interiors.md)|[check_interiors.py](matching/check_interiors.py)|
|[Leaf](matching/Leaf.md)|[check_leaf.cpp](matching/check_leaf.cpp)、[check_leaf_small.py](matching/check_leaf_small.py)|
|[Lengths](matching/Lengths.md)|[check_lengths.py](matching/check_lengths.py)|
|[Mixed](matching/Mixed.md)|[check_mixed.cpp](matching/check_mixed.cpp)、[check_mixed_small.py](matching/check_mixed_small.py)|
|[NoTwo](matching/NoTwo.md)|[check_no_two.py](matching/check_no_two.py)|
|[Route](matching/Route.md)|[check_route.cpp](matching/check_route.cpp)、[check_route.py](matching/check_route.py)|
|[Routes](matching/Routes.md)|[check_routes.cpp](matching/check_routes.cpp)、[check_routes.py](matching/check_routes.py)|
|[Switch](matching/Switch.md)|[check_switch.py](matching/check_switch.py)|
|[Three](matching/Three.md)|[check_three.py](matching/check_three.py)|

### 直線文法

|本文|検査器・資料|
|---|---|
|[Balanced](grammar/Balanced.md)|[check_balanced.py](grammar/check_balanced.py)|
|[BalancedParse](grammar/BalancedParse.md)|[check_balanced_parse.py](grammar/check_balanced_parse.py)|
|[BalancedPowers](grammar/BalancedPowers.md)|[check_balanced_powers.py](grammar/check_balanced_powers.py)|
|[Difference](grammar/Difference.md)|[check_difference.py](grammar/check_difference.py)|
|[Grid](grammar/Grid.md)|[check_grid.py](grammar/check_grid.py)|
|[Join](grammar/Join.md)|[check_join.py](grammar/check_join.py)|
|[Linear](grammar/Linear.md)|[check_layers.py](grammar/check_layers.py)|
|[Ordering](grammar/Ordering.md)|[check_order.py](grammar/check_order.py)|
|[Periodic](grammar/Periodic.md)|[check_periodic.py](grammar/check_periodic.py)|
|[Thirds](grammar/Thirds.md)|[check_thirds.py](grammar/check_thirds.py)、[check_thirds_words.py](grammar/check_thirds_words.py)|
|[ThirdsDual](grammar/ThirdsDual.md)|[check_thirds_dual.py](grammar/check_thirds_dual.py)|
|[Verify](grammar/Verify.md)|[check_slp.py](grammar/check_slp.py)|
