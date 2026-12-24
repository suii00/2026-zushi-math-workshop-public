# 問題01　単体複体上の Nim で偶数の必敗局面を半分にできるか

2026年12月24〜25日（日本時間）の調査と検証。 [英語短報](note.md)・[4頂点以下の証明](small-complexes.md)・[再計算](check.py)

**結論**　通常プレイで $2x$ が必敗でも $x$ は必敗とは限らない。原典は任意の有限単体複体と任意の非負整数局面を対象とする。この範囲で、反例に必要な頂点数は最小 **4** である。4頂点以下では孤立点と3頂点の道、または孤立点と三角形の辺だけを合わせた2型に限る。連結な複体では最小 **5** で、全山が正の反例がある。旧稿の6頂点での最小性は倍化前の全山を0か1に制限したグラフ複体に関するもの。

**全山が正の六山**　$\mathrm{CN}(6,2)$ の倍化前の最大山を7以下に限ると、逆方向への反例は **$(7,2,7,1,5,1)$ の6個の回転だけ**。従って全山が正なら最大山の最小値は7である。元の局面からは最初の二山を4と1に下げると必敗になる。証明は[短報の命題3](note.md)にある。

**円環への応用**　円順に $(6,1,c,0,d,0)$ を置くと、倍化で必勝から必敗になる必要十分条件は $d=c+7$ かつ「$c=13$ または $c\ge10$ で $c\bmod8\in\{2,4,6\}$」。例えば $c=10$ では孤立山17を13に下げると必敗になる。全体を2倍した局面は既に必敗である。一般に $k\ge2,\ n\ge3k$ の $\mathrm{CN}(n,k)$ でも反例が無限にある。$k=2,\ n\ge3$ では両方向が成り立つのは $n\le5$ に限る。[ワークショップの問題01](../../problems/01-circular-nim/notes.md)の目標である $\mathrm{CN}(6,2)$ の必敗局面全体の分類は残る。

**全山が正の無限族**　$X=(1,2,1,u,1,v)$、$h=\min(u,v)$ とする。$X$ が必敗となるのは $|u-v|=1$ かつ $h$ が奇数のときに限る。$2X$ が必敗となるのは $|u-v|=1$ かつ $h\in\{1\}\cup\{20+12j:j=0,1,\ldots\}$ のときに限る。従って $(1,2,1,20+12j,1,21+12j)$ は全て半減則の反例で、最後の山を2減らすと倍化で必敗から必勝に変わる。最大山7の例を含む $(y,2,y,1,5,1)$ でも、半減則が破れるのは $y=7,21,27$ または $y\ge44$ で $y\bmod96\in\{5,11,29,43,51,53,59,77,83,85,87,91\}$ の場合に限る。[短報の命題4](note.md)・[対角線の検算](positive.py)

リポジトリ直下で次を実行する。

~~~sh
python3.12 -B research-round-21/simplicial/positive.py
~~~

[六山の対角線の更新則](../../review/games.md)を使い、二つの断面でそれぞれ3,105欄が $h=23,47$、19,305欄が $h=122,314$ で一致することを確認する。各対角線には、固定四山を上限以下で動かした全組と、残る二山の符号付きの差ごとに、各辺の両端だけを現在値以下にして必敗局面が得られるかと、現在の勝敗を記録する。差の絶対値は固定四山の上限の和に1を足した値で打ち切れる。次の対角線は直前の対角線から一意に決まるので、有限検査と帰納法で全域を覆える。今回の二つの断面は Lean で形式化していない。

## 原典と先行結果の切り分け

| 文献 | 今回の主張との関係 |
|---|---|
| Ehrenborg–Steingrímsson (1996), [Question 9.1, p.30](https://www.ms.uky.edu/~jrge/papers/Simplicial_Nim.pdf#page=30) ・ [pp.31–32](https://www.ms.uky.edu/~jrge/papers/Simplicial_Nim.pdf#page=31) | 倍化の順方向と逆方向を問う。直和への既存公式の活用と4頂点連結14型の必敗条件にも言及し、図6の三角形に葉を付けた型の式を明記している。各型の必敗条件自体に初出の主張はしない。 |
| Horrocks (2010), [Definition 13, p.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r84/pdf/#page=6) ・ [Questions 28–29, p.12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r84/pdf/#page=12) | グラフの辺と孤立頂点を極大面とする。順方向には5頂点の木の反例を与え、逆方向を残した。一様な山に関する問28は別の量化。[第11巡の記録](../../research-round-11/os-results/side-questions-games-words/proof.md)にある定義13の参照ページは原本で6頁と確認した。 |
| [Jenkyns–Mayberry (1980)](https://doi.org/10.1007/BF01784796) ・ [Boros ほか、プレプリント式(3)–(4)、p.3](https://arxiv.org/pdf/1504.06926#page=3) | 三角形の値は後者の $x_0=0$ に再掲された公式で確認した。原著本文は直接確認できていない。三角形と孤立点での反例族は既存公式への代入で得られるため、この例だけで新規性を主張する根拠は弱い。 |
| [Boros ほか、§3.3、p.16](https://arxiv.org/pdf/1504.06926#page=16) ・ [Beideman–Bowen–Müyesser (2020), §1, Corollary 2](https://math.colgate.edu/~integers/ug4/ug4.pdf) | 道の中央を最初の座標に書く。前者の計算表に中央2、端12で上界に達しない最後の列13がある。今回の証明はこの数値を小さい箱から再現し、以降の全列を保証する。値の上下界は後者の既知結果。 |
| [Ehrenborg–Steingrímsson, Proposition 8.3, p.28](https://www.ms.uky.edu/~jrge/papers/Simplicial_Nim.pdf#page=28) ・ [Dufour–Heubach (2013), Theorem 3.1, p.5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p22/pdf/#page=5) ・ [Kadam–Dufour–Heubach (2026), Open Problem 3, p.29](https://arxiv.org/pdf/2604.02587v1#page=29) | 最初の2件は5山の円環で倍化の同値性を与える。最後の文献は3頂点の道と孤立点のゲーム全体を問う。今回の断面はその部分結果である。 |

一般検索で “simplicial Nim” と “converse”, “doubling”, “Horrocks”, “Question 29” を組み合わせ、さらに “Auxiliary Nim”, “extensions of proper Nim” の用語で調べた。OpenAlex の被引用検索で [1996年論文の23件](https://api.openalex.org/works?filter=cites:W2130726189&per_page=100&select=id,title,doi,publication_year) と [2010年論文の6件](https://api.openalex.org/works?filter=cites:W1809103853&per_page=100&select=id,title,doi,publication_year) の題名を確認した。件数は照会時に一覧として取得できた数で、両者には重複があり、書誌の被引用総数欄とは差がある。

2010年論文の被引用先では上表の2件のほか、[七山](https://arxiv.org/pdf/2103.09920)、[拡張円環](https://arxiv.org/pdf/2501.12045)、[emperor sum の拡張](https://arxiv.org/pdf/2202.00197)の本文で関連語を調べた。[Penn (2021) の修士論文](https://uknowledge.uky.edu/cs_etds/104/)は要旨のみ確認できた。この範囲で逆方向への明示的回答や今回の分類・円環への応用を見つけていない。全件の精読や MathSciNet・zbMATH の網羅的な調査はしておらず、優先権は未確認である。

## 検算と次の一手

リポジトリ直下、Python 3.12.16（標準ライブラリのみ）と Lean 4.36.0 で実行。

~~~sh
python3.12 -B research-round-21/simplicial/check.py
lean +leanprover/lean4:v4.36.0 research-round-15/lean/Problem01_DoublingConverse.lean
~~~

前者は順に4,455、28,665、3,645、729、111,375局面を調べ、必敗数78、819、63、70、1,915を得る。各箱で元の局面から必敗への手と倍化後の必敗を確認する。別に道の1,482個の Grundy 値を求め、二つの帰納法の初期条件を検査する。最後に六山の高さ0〜14の全11,390,625局面を逆向きの手の列挙で判定し、40,395個の必敗局面のうち全座標が正の偶数で半分が必勝のものを抽出すると、上記の6個の倍になる。[第15巡の Lean](../../research-round-15/lean/Problem01_DoublingConverse.lean) が証明するのは6頂点の一様な例だけで、最終定理の実行時の依存公理は *propext* と *Quot.sound*。4・5頂点の反例、最小性と無限族は今回の証明・計算に基づく。AI が探索、証明、執筆、文献照合と検算に関与し、人による査読は未実施。

次は、中央1の道の端点6を一般の偶数に替え、倍化前後の差を周期全体で比較する。全山が正の六山では、二つの断面に現れた周期の差をどの固定山の条件で説明できるかが残る。
