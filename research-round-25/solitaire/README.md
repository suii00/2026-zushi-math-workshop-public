# 問題13　辺を一本消すと損失が起きる頻度とその内訳

2026年12月26日。有限単純無向連結グラフで、初期穴を一つ選び、跳べなくなった時点の駒数の最大値を $F$ とする。辺を一本消して連結性を保ちつつ $F$ が下がる同型類を数える。[Beeler と Rodriguez の第5節](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8)から派生した問題で、最大独立集合の半分を残せるかという予想とは別である。

## 25.1　[The oscillating second term in fool’s solitaire](../../output/pdf/oscillation.pdf)

[第21巡の英語稿](../../output/pdf/edge-loss.pdf)では、一辺で一駒以上を失う盤の割合を $p_1(n)$ として、$\log_2 p_1(n)=-n\log_\varphi n+O(n)$ を示した。$\varphi=(1+\sqrt5)/2$ である。[日本語での証明](../../lean/edge-loss/Oscillation.md)を基に、線形項までの証明を一つにまとめた。

$n$ が大きくなっても $\log_\varphi n+n^{-1}\log_2 p_1(n)$ は一点には近づかない。極限点は約 $[-4.67228,-4.32424]$ の区間全体になる。密な部分と先端を結ぶ道の点数は整数なので、道を一つ延ばす費用と入口の隣点を自由に選べる利得が交互に効く。第2節の式は整数の境目を含めて一様である。分母を全同型類とした場合、連結な同型類に限った場合、全てをラベル付きで数えた場合に同じ評価を得た。

### 証明と検査の対応

| 英語稿 | 根拠と追試 |
|---|---|
| 第3〜5節 | [腕が二本ある構成](../../lean/edge-loss/Fork.md)。[局所検査](check_oscillation.py)で長さ 2〜200 の道について重みを 89,152 回比較し、初手、近道を使う手順、長さ 6〜1,000 の偶閉路 498 本での終盤と図2を確認する。有限検査の範囲を超える部分は本文の漸化式を使う。 |
| 第6〜7節 | [浅い部分の設定](../../lean/edge-loss/EdgeLoss/CoreSetting.lean)と[葉を全て目標に含める全域木](../../lean/edge-loss/LeafTree.md)。後者は目標を取り直してよいことが重要である。 |
| 第8〜10節 | [木の補給](../../lean/edge-loss/TreeWords.md)。12 点までが有限証明であり、13 点からは第9節の帰納法である。下記の二実装は同じ補給規則を使う。 |
| 第11〜12節 | [二つの残量による補給](../../lean/edge-loss/Targets.md)、その後の浅い部分の復元、入口の隣点の数え上げ。振動の上下端は本文の関数から求め、図1は [phase.py](phase.py) で描いた。 |

リポジトリの直下から Python 3.12 の標準ライブラリで実行する。`-O` は使わない。

~~~sh
python3.12 -B research-round-25/solitaire/check_oscillation.py
python3.12 -B research-round-25/solitaire/check_unmerged_words.py
cd lean/edge-loss
python3.12 -B supply13_exact_words.py
python3.12 -B check_leaf_tree.py
python3.12 -B check_fork.py
~~~

* [新しい検査器](check_unmerged_words.py)は目標も保つ根付き同型で一つずつ作り、子を順に一つずつ除く計算と、親の二状態での遷移表を使う。12 点では 34,382 組を検査してから、要求語と目標ビットで 16,888 型にまとめる。両上限まで必要なものは 3 組 3 型。これは試した候補内での等号である。
* [元の検査器](../../lean/edge-loss/supply13_exact_words.py)は子を型にまとめてから全順列を調べる。12 点で 16,888 型、両上限に達するのは 3 型。[跳躍を直接調べる別実装](../../lean/edge-loss/Oscillation.md)の 34,821 件は根付き木ごとに対称な目標も個別に調べた数で、同型の扱いが違う。
* 全域木は 6 点までの連結ラベルグラフ 27,476 盤と 164,031 通りの根、近道を加える前後は 65 組の盤と 2,898,672 局面を直接検算した。

### 原稿の組版

[TeX 原稿](oscillation.tex)と図をこのディレクトリから組む場合、ReportLab 4.4.10 と Tectonic 0.17.0 を使用した。図の生成には ReportLab を導入した Python を使う。出力の `phase.pdf` は組版用で、配布する PDF に図を埋め込んである。

~~~sh
python3 -B phase.py
tectonic oscillation.tex
~~~

## 検証の限界

証明・計算・執筆に AI を使用した。有限検査の別実装も AI が作成したもので、人による査読は未了。[Lean で検証した範囲](../../lean/edge-loss/README.md)は局所的な補題や帰納段階などで、英語稿の定理全体には及ばない。新規性は未確認である。同じ盤の何本の辺が損失を起こすかについては[本数の分布](../../lean/edge-loss/AllPhases.md)に続く。
