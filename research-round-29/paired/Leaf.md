# 問題13　指定された葉からの半分下界を Lean で確かめる

2026年12月28日。[指定穴の定理](../half/LowSupport.md)第2節を [Leaf.lean](Leaf.lean) で証明した。原問は初期穴を選べるが、この定理では **どの葉を指定されても** 半分を残せる。連結性を仮定する。

~~~lean
theorem half (conn : Connected G S) (leaf : LeafAt G S z x) :
    alpha G S ≤ 2 * f G S {z}
~~~

$S$ は有限な盤、$G$ はその外にも点があってよい単純無向グラフ。$z$ は盤の中で $x$ にのみ隣接する。これだけで二点以上になる。$f$ は穴集合から始め、通常の合法跳躍だけを行い、止まった時点での駒数を最大にしたもの。点や辺に対する追加の仮定はない。

[公開版 v1.0.0](https://github.com/avigshragai/fools-solitaire-lean/tree/944a5b489ec923bffc78b57ec8b39298c44d12b5)の得点、独立数、葉、連結性、合法手を直接使った。同版の [PrescribedBound と NestedBound](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Induction/Contracts.lean)、[葉からの二手順の下界](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Prescribed/LeafPair.lean)、対不等式を使う。

* `path_from_contact` は接点を穴にして一手もなければ、その得点と隣点からの得点の和が独立数を超えることを使う。
* `fork` は三手を共通とし、四手目で得る二つの穴集合までを検証する。本文の二手目と三手目は触る点が互いに素であり、形式証明ではこの二手を入れ替えた。
* `combine` は二つの部分の最適手順と葉に残す一駒を合成する。`half` は反例を仮定してこの二手順を [Q と P](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Core/Model.lean) で評価し、矛盾を導く。

[公開版の再ビルド方法](../../lean/solitaire-half-audit/README.md)に従って別の作業場所に上記版をビルドする。Lean と Mathlib は v4.38.0-rc2。リポジトリの直下から `release` をその作業場所とし、[検査器](verify_transfer.py)を実行する。

~~~sh
python3.12 -B research-round-29/paired/verify_transfer.py "$release"
~~~

公開入力 140 ファイルと公開された `Final.lean` の出力の一致を確認した。[転送の五定理](Paired.md)に続き、`Leaf29.half` は警告をエラーとした検査に合格し、依存公理は `propext, Classical.choice, Quot.sound`。依存先も含めて別に書き出し、`leanchecker` と `leanchecker-paranoid` の双方が受理した。これは公開証明を使う一つの形式証明の再検査である。低点の隣点を全て制限する段階は手証明である。初出は未確認。AI による研究と検査で、人による査読は未了。
