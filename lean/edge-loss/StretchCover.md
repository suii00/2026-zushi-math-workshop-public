# 問題13　道の長さの分割を Lean で確認する

2026年12月26日。[閉路階数四の二連結盤](RankFourStretch.md)と[葉のない盤](RankFourLeafless.md)では、有限個の手順から任意の細分を覆うため、長さを二点ずつ増やして範囲を分けた。[Lean の証明](EdgeLoss/StretchCover.lean)ではこの分割を任意の区間数で扱う。

## 検査器との対応

$z_i$ は根で分けた後の区間 $i$ の内点数である。区間数を $m$ とする。`Region` は下端 `lo` と、さらに二点ずつ増やせる区間を示す述語 `free` を持つ。`Fits B z` は各下端以上、下端と同じ偶奇、自由でない区間では下端に一致することを意味する。$z_i$ には上限を置かない。

|[検証側](stretch_verify.hpp)の処理|Lean|結論|
|---|---|---|
|`push` と固定の指定|`grow_iff`|自由な一成分を二つ増やし、別の指定成分を固定した範囲は、元の範囲でその一成分が下端より大きく、指定成分が下端と一致する部分に等しい。|
|`split_parallel`|`parallel`|ともに下端が零の平行二区間の少なくとも一つが正である範囲は、先の区間を増やす枝と、それを固定して後の区間を増やす枝で尽くされる。|
|`split_remaining`|`partition`、`unique_child`|その手順で覆う部分の外では、手順で延ばせる集合 $S$ に入らず初めて下端を越える位置が子を一意に決める。|
|検査した全分岐の結合|`Cover`、`sound`|各分岐について下記の条件を満たす有限の証明木があれば、対象範囲の全ての有効な $z$ で目標が成り立つ。|

`Cover valid goal B` の二つの構成子は、平行区間で分ける段階と、手順を一つ与える段階に対応する。前者は、有効な盤で該当の両区間が零になることはないと要求する。後者は、$S$ の外で下端に一致する範囲で目標が成り立つことを要求する。いずれも残る子に証明木を要求する。動かせない区間から始まる空の枝は要求しない。`sound` は証明木の帰納法で二つの分割を組み合わせる。

## 手数の算術と限界

`transfer` では、原稿の $5(H+\alpha-n)\le n-1$ を自然数の減算を使わず $5(H+\alpha)+1\le6n$ と書いた。$n\le53$ の下で、手数と独立数に $k$、点数に $2k$ を加えても同じ不等式が成り立ち、超過も 10 以下となる。`arm_cost` では[根を道に移す方法](RankFourLeaves.md)の最後の三つの切り上げを合わせた評価を確認した。

これで検証したのは分割の論理と手数の算術である。個々の手順と C++ の実行記録から `Cover` の具体的な証明項を作る部分は未了である。核の分類、手順を同時に延ばせること、根の移動の合法性、独立数の変化まで含む定理全体の形式化も未了である。

## 追試

このディレクトリで固定の Lean 4.37.0-rc1 と Mathlib を用いる。

~~~sh
lake --fail-level=warning build
lake env lean -DwarningAsError=true EdgeLoss.lean | diff -u axioms.log -
REPLAY_MODULE=EdgeLoss.StretchCover lake env lean -s65536 -DwarningAsError=true replay_one.lean
~~~

差分は空、最後は `replayed EdgeLoss.StretchCover`。七定理で表示される依存公理は `propext`、`Classical.choice`、`Quot.sound` に限る。AI による検証であり、人手での査読と先行研究との十分な照合は未了である。
