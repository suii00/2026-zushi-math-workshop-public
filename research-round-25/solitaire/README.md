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
* 全域木は 6 点までの連結ラベルグラフ 27,476 盤と 164,031 通りの根、近道を加える前後は 65 組の盤と 2,898,672 局面を直接検算した。第5節の近道の手順は十分大きい盤で使う。例えば遠端が三角形、道の長さが 2 または 4 なら、接続先が一点でも二点でも近道を加えた盤で目標より一駒少ない。検査の範囲では遠端が四点以上のときに目標に届く。

### 原稿の組版

[TeX 原稿](oscillation.tex)と図をこのディレクトリから組む場合、ReportLab 4.4.10 と Tectonic 0.17.0 を使用した。図の生成には ReportLab を導入した Python を使う。出力の `phase.pdf` は組版用で、配布する PDF に図を埋め込んである。

~~~sh
python3 -B phase.py
tectonic oscillation.tex
~~~

## 25.2　[How many edges cost a peg in fool’s solitaire?](../../output/pdf/loss-counts.pdf)

辺を一本消して連結性を保ったとき、駒数の最大値が下がる盤を数える。一つの盤にそのような辺が何本あるかを $D$ とする。$D\ge1$ の盤から一様に選ぶと、大部分で $D=1$ である。第2節の式は $D$ の条件付き分布を全変動距離 $O(1/\sqrt n)$ で近似し、整数の境目にも使える。第3節はさらに、境目から離れたところで $D=2$ の確率が道の長さの偶奇でどう変わるかを示す。

たとえば $p=\lceil\log_\varphi(n\sqrt5)\rceil$ とし、$p-\log_\varphi(n\sqrt5)$ が $(\log_\varphi(3/2),1)$ の固定閉区間にあるとする。$p$ が奇数のとき二本の確率は $1/(2\log_\varphi n)$ に漸近し、偶数のときは $(\log_2\varphi)/n$ に漸近する。後者は全変動距離の誤差に隠れるので、別に数える必要がある。

### 証明と検査の対応

| 英語稿 | 根拠と追試 |
|---|---|
| 第4節 | [形の限定](../../lean/edge-loss/Rigidity.md)と[個数を数える前提](../../lean/edge-loss/Multiplicity.md)の第1〜2節を引用する。ここでの木と追加辺の有限検証は参照先に依存する。重みによる逆向きの十分条件は 25.1 の第4〜5節。 |
| 第5〜8節 | [同時確率の相対誤差](../../lean/edge-loss/Relative.md)。3〜6 点で条件付き確率の比較 1,023 件。 |
| 第9〜12節 | [整数境界を含む分布](../../lean/edge-loss/AllPhases.md)。入口の交換を 216,092 局面で検算し、[二本への遷移](../../lean/edge-loss/Double.md)の次数を替えた計算も照合。 |
| 第13〜15節 | [内部の弦](../../lean/edge-loss/Chord.md)を長さ 5〜20 で 25,704 通り、[必ず選ばれる点](../../lean/edge-loss/ForcedPair.md)を 4〜6 点で 492、11,250、469,512 通り検算した。[19 点の反例](../../lean/edge-loss/EvenPair.md)は外側の二本も損失を起こす。 |
| 第16節 | [数値計算](loss_law.py)は第2節の近似式を評価する。表の桁数は実際の確率の精度を保証しない。第3節の偶数の場合の補正は表には含めていない。 |

### 再現

リポジトリの直下から実行する。Python 3.12 標準ライブラリ、C++20 を使用。引数なしの数値計算では $n=64,89,90,144$ の二つの数え方について、対数を使う計算と 60 桁の十進演算で直接和を取る計算を比較する。全 8 件で割合の二進対数の差は $10^{-9}$ 未満、比の差は $10^{-7}$ 未満、分布の絶対差の和は $10^{-10}$ 未満。

~~~sh
python3.12 -B research-round-25/solitaire/loss_law.py
python3.12 -B research-round-25/solitaire/loss_law.py 512 1024 1080 2048
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic research-round-25/solitaire/forward_even.cpp -o /tmp/forward_even
/tmp/forward_even
cd lean/edge-loss
python3.12 -B check_relative.py
python3.12 -B check_phase.py
python3.12 -B check_double.py
python3.12 -B check_peaks.py
python3.12 -B check_chord.py
python3.12 -B check_even_pair.py
python3.12 -B check_forced_pair.py
~~~

[前向きの別実装](forward_even.cpp)は 19 点の例で全ての初期穴から合法手をたどる。元の最大値は 8。削除すると 7 になる辺は 7–8 と 7–9 の二本、8 のままは 41 本、橋は 7 本。最大独立集合から逆向きに調べる [Python 版](../../lean/edge-loss/check_even_pair.py)と一致する。[TeX 原稿](loss-counts.tex)はそのディレクトリで `tectonic loss-counts.tex` として組版する。使用版は 0.17.0。

### 配布版との照合

補助ファイルのない状態から配布版と同じ配置で組むときは、上記の版の Tectonic で補助ファイルを残し、もう一度実行する。図を生成したディレクトリで次を実行する。今回の照合では取得済みの組版用ファイルを使い、`--only-cached` を付けた。

~~~sh
for name in oscillation loss-counts
do
    tectonic --keep-intermediates "$name.tex"
    tectonic --keep-intermediates "$name.tex"
done
~~~

初回の組版だけでは、二本目の 2〜3 ページにわずかな縦位置の違いが出た。補助ファイルを使った再組版では全 28 ページの描画結果（144 dpi）と全 90 件のリンクの位置と行き先が配布版に一致した。作成日時などは比較から除いた。

## 検証の限界

証明・計算・執筆に AI を使用した。有限検査の別実装も AI が作成したもので、人による査読は未了。[Lean で検証した範囲](../../lean/edge-loss/README.md)は局所的な補題や帰納段階などで、英語稿の定理全体には及ばない。新規性は未確認である。二本の確率の精密な評価を整数境界付近に延ばす問題が残る。
