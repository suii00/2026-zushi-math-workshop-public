# 問題13　Hexagon に初めて投稿するときの手引き

まず[確認用の PDF](../../../output/pdf/solitaire-gain.pdf) を開きます。**投稿時に選ぶファイルは [main.tex](main.tex) 一つです。** `.tex` は数式と組版の指示を含むテキスト原稿です。図と参考文献も中に書いてあるので、画像、文献ファイル、ZIP の用意は要りません。変更がなければ、手元に TeX をインストールせずに進められます。

## 原稿を読む順番

[日本語の教材](../../../output/html/solitaire-gain-ja.html)をブラウザで開くと、論文の図の手を一手ずつ試せます。第1節は教材の「2駒の上限」、第2節は「5駒の候補」「逆向きの証明」「9点から先」に対応します。教材は手元での学習用です。

- **2ページの図から**　破線の辺 $56$ を消し、4 を空けて $(2,3,4)$、$(0,1,2)$ と跳ぶと、六駒で手が尽きます。破線を戻すと $(5,6,0)$、$(7,0,6)$ の二手が続き、四駒になります。下の表が、別の初期穴や手順を選んでも五駒は残せない理由です。
- **1ページの定理へ**　最初の穴を自由に選べる有限単純無向グラフで、辺 $e$ を消した後も連結なら $F(G-e)\le F(G)+2$ です。削除後の最適手順を元の盤で再現し、必要なら図のように最大二手で終わらせます。
- **主張の範囲**　[REGS 2013 の Question 3](https://dwest.web.illinois.edu/regs/foolsol.html) のうち増加幅を扱います。減少幅や問題13の半分予想は別の問いです。[Lean で確認した範囲](../README.md)は上界と九点の等号例です。[九点以上の各点数で達成できること](../../edge-loss/Reverse.md)は原稿の手証明で示しています。人による専門査読と新規性の確認は残っています。

表を確かめるには、破線を含む図で辺 $07,18,23,56$ に印を付けてください。どれも終局には少なくとも一つ穴が要ります。五駒残せたとすると、穴は各辺に一つずつで、どの辺にも使っていない 4 に必ず駒があります。そこから順に 3 は穴、2 は駒、1 は穴と決まります。5 か 6 の一方に駒があるので 0 も穴です。

5 と 6 の対称性から、穴を $0,1,3,5$ として構いません。この四点にだけ駒を置いてみます。もとの手順があれば、駒と穴を交換して手順を逆にたどることで最後は一駒になるはずです。ところが表のどの進め方でも二駒か三駒で手が尽きます。余分な葉を 0 に付けても、表の最初の二行で着地点の選択肢が増えるだけです。

## 入力の準備

[同じワークショップから生まれた掲載例](https://hexagonmath.org/2611.00579v1)を参考に、要旨、数学分類、キーワード、証明、AI の貢献、参考文献を整理しました。今回の原稿は個人名義です。問題に取り組む機会をくれたワークショップの運営者・参加者と、発表を後押ししてくださった洞先生への謝辞を設けています。証明の検証を謝辞の方々に帰していません。

1. [Hexagon の Submit](https://hexagonmath.org/submit) から ORCID でサインインします。初めてなら [ORCID iD の登録](https://orcid.org/register)ができます。
2. 著者欄と PDF の著者情報は **Hideto Iitsuka**、1ページ下部の ORCID iD は [0009-0004-2208-7343](https://orcid.org/0009-0004-2208-7343) です。投稿画面の表示と照らし合わせます。所属や連絡用メールは原稿に入れていません。
3. ソースに `main.tex` を指定します。入力用の題名と要旨は下にあります。分類の候補は **math.CO**（組合せ論）、MSC2020 は **[05C57](https://hexagonmath.org/api/v1/msc?q=05C57&scope=assignable)**（グラフ上のゲーム）です。

**Title**

~~~text
How much can edge deletion increase the fool's solitaire number?
~~~

**Abstract**

~~~text
In fool's solitaire the player chooses one initial hole and maximizes the number of pegs left when no jump remains. Deleting an edge while preserving connectivity can increase this number by at most two. We prove this by restoring the edge and finishing in at most two more jumps. For each order at least nine, we give an example attaining the bound.
~~~

## 公開前に決めること

| 項目 | 今回の記入の目安 |
| --- | --- |
| Contributors | 公表する人の氏名と ORCID を確認します。AI は使ったツールとして申告します。 |
| Text origin | この英語原稿のままなら `Primarily AI-generated text` が該当します。書き直した場合は最終稿に合わせます。 |
| Human understanding | 人が実際に確かめて理解した範囲を、全部・一部・なしから選びます。一部なら、どこまでかを Provenance に明記します。Lean の検証結果と人の理解は別々に扱います。 |
| Tools / Provenance | 下の英文をたたき台にして、使ったツールと確認内容を補います。 |
| Formalizations | 任意です。Prove2Me などで公開済みの定理があればリンクできます。非公開の下書きへのリンクや Lean ファイルは添えません。 |
| License | 選択肢の条件を読み、この版の配布に同意できるものを選びます。 |

**Provenance の文例**

~~~text
This paper builds on the author's Japanese research notes dated 25 December 2026. AI tools helped develop the mathematical arguments. OpenAI Codex drafted the English text and prepared the Lean proofs. The general upper bound and the nine-vertex example were checked locally in Lean 4.33.1. Section 2 proves sharpness for all orders at least nine by a direct argument.
~~~

**人が確認した範囲**は上の文例に含めていません。たとえば「元の盤でも全ての手を再現できる理由」「一手か二手で $Z$ を一点縮められる理由」「四駒からの表が全ての初手を尽くす理由」を自分でたどり、実際に確認した内容に沿って申告してください。

まず投稿者だけが見られる **Preview** で、著者表記、図の破線、表の四行、引用番号を確認します。ここで止めて構いません。最終提出前には正しさ、数学的な関心、引用の適切さ、提出・配布する権限を確認します。公開された版は取り下げても書誌情報と版の履歴が残ります。Hexagon への掲載は専門査読を意味しません。

[公式投稿規定](https://hexagonmath.org/about)と[公開仕様](https://hexagonmath.org/api/v1/openapi.json)に基づく準備用メモです（2026年12月27日確認）。[Prove2Me を参照している掲載例](https://hexagonmath.org/2612.05979v1)もあります。

## 数学的な点検と追試

2026年12月27日に AI で再点検しました。次の三点を区別しています。

1. **上界**　削除後の盤 $H$ で打てた手は、消した辺を戻した $G$ でも全て打てます。着地点と出発点が辺で結ばれていても構いません。$H$ の終局の各駒には空いた隣点があります。一手目で入った点に隣駒がなければ、ほかの駒が使っていた空点は失われません。隣駒があれば跳び返すと、もとの配置から二駒が消えるだけです。どちらでも新たに隣り合う駒は生じず、出発点を被覆 $Z$ から外せます。[Lean の再生手順と公理](../README.md)も参照してください。
2. **等号例**　独立集合は一辺を戻しても片端を除けば独立です。駒数が二つも変わるのは、独立な配置の一部に一穴から到達できないためです。表の「二駒か三駒で終わる」は、逆向きの証明で $C=\{0,1,3,5\}$ に駒を置いたときに限ります。九点の $G$ で通常どおり 0 だけを空けると、$(8,1,0),(5,0,1),(2,1,0),(6,0,1),(4,3,2),(2,1,0),(7,0,1)$ の七手で 1 の一駒だけにできます。
3. **既報との差**　[Beeler–Rodriguez, pp.474–475](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=3) の系1.2と定理2.1は補集合からの逆向きの手順と終局の独立性に関係します。[同論文 §5(i), p.479](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8) の問いは減少幅です。[先行研究の調査](../../edge-loss/PriorSolitaire.md)に加え、公開文献・arXiv・Hexagon を `fool's solitaire`、`edge deletion`、`edge addition`、`solvability range` などで照合しました。増加の二駒上界とその達成を示す別の報告は確認できませんでした。公開済みの[日本語ノート](https://github.com/suii00/2026-zushi-math-workshop-public/blob/eb461e4d13d5f26bda175e6f5df8d2fb54c84809/lean/edge-loss/Reverse.md)を明記し、初出は主張していません。

### 二手で終わる続きの選び方

九点で $H$ の終局の穴が $0,1,3$ のとき、辺 $56$ を戻して $(5,6,0)$ と跳びます。次に $(7,0,6)$ を選べば四駒で止まります。一方、$(7,0,1)$ を選ぶとさらに跳べます。例えば $(1,2,3),(4,3,2)$ と続けると二駒で止まります。最初の跳び方の向きも区別して数えると、追加二手が四通り、三手が四通り、四手が二通りです。$F$ は最大残数なので、二手以内で終わる続きが一つあれば上界の証明に足ります。

[表と到達局面の検査](../check_example.py)は Python 3.12 の標準ライブラリで実行できます。九〜十五点の構成例で全ての初期穴と合法手をたどり、逆向きの表については各行の遷移先も照合します。[教材の検査](../check_lesson.mjs)は Node.js 22 で同じ七例と上記の手順数を確認します。リポジトリ直下で次を実行します。

~~~sh
python3.12 -B lean/solitaire-gain/check_example.py
node lean/solitaire-gain/check_lesson.mjs
~~~

左から頂点数、削除前の最大駒数、削除後の最大駒数、四駒から逆にたどったときの終局駒数の一覧です。

~~~text
9 4 6 [2, 3]
10 5 7 [2, 3]
11 6 8 [2, 3]
12 7 9 [2, 3]
13 8 10 [2, 3]
14 9 11 [2, 3]
15 10 12 [2, 3]
~~~

この検査は有限です。全ての $n\ge9$ で成り立つ根拠は、追加の葉が表の最初の二行にしか現れず、どちらでも初手で独立になることです。

### 二つの Lean プロジェクトと検証範囲

2026年12月27日に次の二つを再生しました。原稿中の日本語ノートへのリンクは、短報に先立つ証明を参照しています。

| 対象 | 確認した範囲 |
| --- | --- |
| [日本語ノートの時点](https://github.com/suii00/2026-zushi-math-workshop-public/blob/eb461e4d13d5f26bda175e6f5df8d2fb54c84809/lean/edge-loss/Reverse.md)の Lean 4.37.0-rc1 | [TargetRepair.adding](../../edge-loss/EdgeLoss/TargetRepair.lean) が式 (1) を証明します。追加辺が一本なら片端を被覆に取れます。この版の等号族は手証明です。 |
| [短報の Lean 4.33.1](../README.md#lean-の証明) | [gain_le_two](../SolitaireGain/Gain.lean) が一辺の不等式、[Nine.sharp](../SolitaireGain/Nine.lean) が九点での $4,6$ を証明します。短報用コードは日本語ノートのリンク先の版には含まれません。 |

[日本語ノートの環境](../../edge-loss/README.md)では、`lean/edge-loss` で `lake --fail-level=warning build EdgeLoss.TargetRepair` と `lake env leanchecker --verbose EdgeLoss.TargetRepair` を実行します。短報用の六モジュールも再ビルドし、`leanchecker` で再生しました。[入口の五定理](../SolitaireGain.lean)の依存公理は各々 `propext`、`Classical.choice`、`Quot.sound` です。任意の $n\ge9$ に対する等号族は第2節の手証明です。

### 引用を補う候補

**2026年12月28日追記**　[再調査の第2章と第5章](../literature/recheck/report.md)で、公開補題 `repair_jump` から上界が出ることと、追加の引用案を示しました。投稿前にこの補題と下記の資料を併せて確認してください。

[関連論文の調査報告](../literature/report.md)の第5章に、本文二か所に入れる英文案を置きました。以下は検討用です。現在の `main.tex` と PDF には未反映です。

- [Beeler–Hoilman、2012年、定理3.1の証明](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p127.pdf#page=6)は、二重星で跳び返して両端の駒を消します。既に引用している2011年の論文とは別の文献です。
- [K. Harish、2026年、v1.0.0](https://doi.org/10.5281/zenodo.21285776) の表から、九〜十四点の全例で削除前後の最大駒数を再現できます。辺を対応させて差を求めたのは今回の調査です。配布物は付随論文の併記を求めています。題名は確認できましたが、本文と掲載先は未確認です。
- [問題13のワークショップメモ](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/#ai-notes)（2026年11月14日、AI メモ）は、一般配置で被覆の一点につき高々三手を使う議論の中で、同じ跳び返しを使っています。短報では各駒に空いた隣点があることを保つので、三手目が要りません。メモの十二点の反例では、駒のある葉 2 の唯一の隣点 0 にも駒があります。上の Python 検査で、八駒から二駒か三駒で終わることを確認できます。被覆数は二ですが、少なくとも五手かかります。
- [Beeler–Green–Harper, *Peg Solitaire on Caterpillars*, Integers 17 (2017), G1, §4, 定理6(ii)](https://zenodo.org/api/records/10657409/files/rg1.pdf/content#page=12) で、背骨を $0,1,2,3$ とすると、頂点 4 は 3 の葉です。削除後の木は $H=P_4(n-6,1,0,1)$ なので、既知の式は $F(H)=(n-6)+1+0+1+1=n-3$ を与えます。辺 $56$ を持つ $G$ は三角形を含むため、この木の定理は使えません。短報では $F(G)=n-5$ まで示して二駒差を確定します。

## 手元で PDF を作り直す場合

リポジトリのルートで実行します。TeX Live 2026 の pdfLaTeX で確認しました。2回目で引用番号が確定します。出力先にできる `main.pdf` は A4 判2ページで、未解決の参照がないことを確認します。

~~~sh
build_dir="$(mktemp -d)"
cp lean/solitaire-gain/hexagon/main.tex "$build_dir/"
cd "$build_dir"
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~
