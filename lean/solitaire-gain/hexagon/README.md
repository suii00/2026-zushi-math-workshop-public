# 問題13　Hexagon に初めて投稿するときの手引き

まず[確認用の PDF](../../../output/pdf/solitaire-gain.pdf) を開きます。**投稿時に選ぶファイルは [main.tex](main.tex) 一つです。** `.tex` は数式と組版の指示を含むテキスト原稿です。図と参考文献も中に書いてあるので、画像、文献ファイル、ZIP の用意は要りません。変更がなければ、手元に TeX をインストールせずに進められます。

## 原稿を読む順番

- **2ページの図から**　破線の辺 $56$ を消し、4 を空けて $(2,3,4)$、$(0,1,2)$ と跳ぶと、六駒で手が尽きます。破線を戻すと $(5,6,0)$、$(7,0,6)$ の二手が続き、四駒になります。下の表が、別の初期穴や手順を選んでも五駒は残せない理由です。
- **1ページの定理へ**　最初の穴を自由に選べる有限単純無向グラフで、辺 $e$ を消した後も連結なら $F(G-e)\le F(G)+2$ です。削除後の最適手順を元の盤で再現し、必要なら図のように最大二手で終わらせます。
- **主張の範囲**　[REGS 2013 の Question 3](https://dwest.web.illinois.edu/regs/foolsol.html) のうち増加幅を扱います。減少幅や問題13の半分予想は別の問いです。[Lean で確認した範囲](../README.md)は上界と九点の等号例です。[九点以上の各点数で達成できること](../../edge-loss/Reverse.md)は原稿の手証明で示しています。人による専門査読と新規性の確認は残っています。

表を確かめるには、破線を含む図で辺 $07,18,23,56$ に印を付けてください。どれも終局には少なくとも一つ穴が要ります。五駒残せたとすると、穴は各辺に一つずつで、どの辺にも使っていない 4 に必ず駒があります。そこから順に 3 は穴、2 は駒、1 は穴と決まります。5 か 6 の一方に駒があるので 0 も穴です。

5 と 6 の対称性から、穴を $0,1,3,5$ として構いません。この四点にだけ駒を置いてみます。もとの手順があれば、駒と穴を交換して手順を逆にたどることで最後は一駒になるはずです。ところが表のどの進め方でも二駒か三駒で手が尽きます。余分な葉を 0 に付けても、表の最初の二行で着地点の選択肢が増えるだけです。

## 入力の準備

1. [Hexagon の Submit](https://hexagonmath.org/submit) から ORCID でサインインします。初めてなら [ORCID iD の登録](https://orcid.org/register)ができます。
2. 原稿の著者欄は [CITATION.cff](../../../CITATION.cff) に合わせて `suii00` と仮置きしています。公表名を変えるときは `main.tex` の3行目で `\newcommand{\byline}{suii00}` の最後の波括弧内を変更します。ここを変えると PDF の著者情報も変わります。出典欄のリポジトリ名義はそのままにします。
3. ソースに `main.tex` を指定します。入力用の題名と要旨は下にあります。分類の候補は **math.CO**（組合せ論）、MSC2020 は **[05C57](https://hexagonmath.org/api/v1/msc?q=05C57&scope=assignable)**（グラフ上のゲーム）です。

**Title**

~~~text
How much can edge deletion increase the fool's solitaire number?
~~~

**Abstract**

~~~text
In fool's solitaire, one chooses a single initial hole and tries to leave as many pegs as possible when no jump remains. Deleting one edge while keeping the graph connected can increase this maximum by at most two. Equality holds for a family of graphs of every order at least nine. The upper bound follows by repairing a terminal position in at most two jumps. For sharpness we reverse the play and examine just four pegs.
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
OpenAI Codex drafted the English text from the cited Japanese workshop notes and assisted with the proofs and their verification. The general upper bound and the nine-vertex example were checked locally in Lean 4.33.1. The extension to every order at least nine is proved in Section 2 by a direct argument.
~~~

まず投稿者だけが見られる **Preview** で、著者表記、図の破線、表の四行、引用番号を確認します。ここで止めて構いません。最終提出前には正しさ、数学的な関心、引用の適切さ、提出・配布する権限を確認します。公開された版は取り下げても書誌情報と版の履歴が残ります。Hexagon への掲載は専門査読を意味しません。

[公式投稿規定](https://hexagonmath.org/about)と[公開仕様](https://hexagonmath.org/api/v1/openapi.json)に基づく準備用メモです（2026年12月27日確認）。[Prove2Me を参照している掲載例](https://hexagonmath.org/2612.05979v1)もあります。

## 手元で PDF を作り直す場合

リポジトリのルートで実行します。TeX Live 2026 の pdfLaTeX で確認しました。2回目で引用番号が確定します。出力先にできる `main.pdf` は A4 判2ページで、未解決の参照がないことを確認します。

~~~sh
build_dir="$(mktemp -d)"
cp lean/solitaire-gain/hexagon/main.tex "$build_dir/"
cd "$build_dir"
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~
