# 第32巡の追試

2026年12月30日。[研究索引](README.md)と[証明の依存関係と評価](Review.md)も参照。以下はリポジトリ直下からの実行例である。各報告に単独でのコマンド、数表の列の意味、一般証明と計算の境界を記した。

## 1　まとめて照合する

[追試前の確認](../SECURITY.md#追試を始める前に)の後、Python 3.12 の標準ライブラリ、C++20、Lean を用意する。確認時は Python 3.12.16、Apple Clang 21、[このプロジェクトの Lean 4.37.0-rc1](../lean/edge-loss/lean-toolchain) と取得・ビルド済みの依存先を使用した。アサーションを無効にしない。全体を複製した作業ディレクトリを使う。[第31巡の表](../research-round-31/matching/check_quarter.cpp)や[木の結合規則](../lean/edge-loss/audit_tree_rules.py)も読み込む。

~~~sh
python3.12 -B research-round-32/verify.py --jobs 3
~~~

全てが通ると最後は次の一行になる。

~~~text
checks 61 failures 0
~~~

[検査器](verify.py)は指定しなければ一件ずつ、同時に最大三件まで実行できる。結果を入力順に表示するため、最初の [Twelve](matching/Twelve.md) が終わるまで他の結果も画面に出ないことがある。個別の群を指定できる。

~~~sh
python3.12 -B research-round-32/verify.py --jobs 3 counts counter verification cuts lean
python3.12 -B research-round-32/verify.py --jobs 3 matching
~~~

|群|数表のある報告|照合する行数|内容|
|---|---:|---:|---|
|matching|23|161|指定根の評価、表の閉性、被覆数とマッチング、木の手数|
|counter|12|143|収支、代表選択の反例、細分、指定穴の等号、周期と格子|
|counts|18|76|射影、計数、語の圧縮、指定回数、到達、比較とホーム集合|
|cuts|2|9|補給点の切断条件、計数と補間|
|verification|3|9|途中の座標と閾値、可逆性、全配置での残数|
|合計|58|398|これに Lean 三ファイルを加えて61件|

報告から期待する数表を読み、空白の違いを除き、実行結果に全行が同じ順で現れるかを調べる。検算器によっては基になった別の報告の出力も繰り返すため、掲載していない行は許す。表そのものがない、該当する行がない、プログラムが異常終了する、Lean の版または公理出力が違う場合に失敗とする。ビルドや一部の C++ ソースの生成は一時ディレクトリを使う。実行するプログラム名は検査器の中で指定し、文書のコマンドは実行しない。

**今回の実行。** 初回の一括実行では [SLPChecks](counts/SLPChecks.md) の出力欄だけを読み取れなかった。見出し直後の例と末尾の検算結果を分けて後者の七行を読むよう変更した。matching の既存17件が全て通り、追加の [Leaves](matching/Leaves.md) 六行も個別に同じ検査関数で確認した。残りの四群と Lean を再度まとめて実行し、追加の [Sharp](counter/Sharp.md)、[Two](verification/Two.md) の追加列を含めて 38 件、失敗零であった。[木の和集合](matching/Union.md)の四行を個別に追加照合した。[群の終点](matching/Lift.md)の2行も同じ関数で確認した。[結合グラフ](matching/Join.md)は葉根を含む7行を同じ関数で確認した。[四点の道](matching/Four.md)の七点例、八点までの検査、七点の分類の逆向きの検査、十二・十三点の三穴条件を含む15行も追加照合した。[直径四の木での二部の残数](matching/Spider.md)の9行も同じ関数で照合した。上の61件はこの照合の合計である。

## 2　何が再現できるか

* **一般の係数。** [奇閉路の交換](matching/Odd.md)で使う型の全生成 280,799 件、根 38,249 件について、二回の走査で得点和に反する生成がない。二回目は和の候補を省略しない。同期する語の生成、組の型、最終配置の解釈は共通である。指数の下界 $11/3$ には、これとは別にグラフの分解と応答の手証明が要る。[六組](matching/General.md)と[十二組](matching/Twelve.md)は途中の別の評価であり、両走査の一致とも最終下界の独立証明とも数えない。
* **指定穴。** [全標識付き連結盤の原規則による検算](verification/check_two.cpp)は、穴が空集合でない全配置を七点まで比較する。全ての大きさでの[盤全体からの下界](verification/Many.md)、[占有部分からの下界](verification/Occupied.md)、[多穴への拡張](counts/OccupiedMany.md)は手証明である。新しい二穴の証明が参照する多穴の稿は、その第2節の低点の補題だけである。[最良性の検算](counter/check_sharp.py)では指定した族の手と不変量を調べる。
* **根と順序。** [有料手からの射影](counts/check_project.py)は駒と穴から作った手を対応させ、その後に全終点を比較する。[収支の検算](counter/check_projection.py)は別の実装である。[代表の補修](counter/check_collision.py)は小さい領域の局所置換を全検査する。[合法列の検証器](counts/slp_verify.py)は[構成器](counts/slp.py)の費用や木を参照せず、出力された直線文法から回数と途中の上限・下限を復元する。
* **計算量。** [倍・半分の手](counts/Dyadic.md)の実行再生は帰着の一方の向きの小例である。任意の順番を排除する必要性は整数の補題と手証明による。[文法の長さの下界](counts/DyadicWords.md)、包含・一致の上界、半線形集合を扱う量化の全ては数表で確認できない。元の論文での仮定との対応を各稿に記した。

## 3　Lean の範囲

~~~sh
cd lean/edge-loss
lake env lean --version
lake env lean ../../research-round-32/matching/General.lean
lake env lean ../../research-round-32/counts/Price.lean
lake env lean ../../research-round-32/counts/Parity.lean
~~~

|ファイル|定理数|検証した含意|含まれない部分|
|---|---:|---|---|
|[General](matching/General.lean)|7|得点の合成、二手順と補正を含む係数の計算|分解、結合規則と閉性|
|[Price](counts/Price.lean)|4|[直線文法](counts/SLP.md)で木や閉路にかかる費用の評価|木の選び方、合法列の生成、全段階の計算量|
|[Parity](counts/Parity.lean)|2|[鎖の偶奇と上段の収支](counts/Parity.md)|量化式からの構成、各端点との対応|

13定理全てについて公理出力は propext、Classical.choice、Quot.sound だけである。三ファイルに未証明箇所や公理の追加はない。これらは個別に検証するファイルであり、リポジトリの全プロジェクトを再ビルドしたという意味ではない。証明と検査は AI による。人による査読と先行研究との重複の確認は残る。
