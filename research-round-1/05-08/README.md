# 問題05〜08の初回探索（2026年11月26日）

## 08 二進語のアーベル立方

Rao–Rosenfeld は、二進語で、三つのブロックの共通長（周期）が3以上のアーベル立方をすべて避ける長さ2,500の語の存在を報告した。今回の明示語は長さ3,749で、同条件の構成下界を1,249文字引き上げる。先に固定した長さ3,218の語も別の証人として保存した。無限語の存在と現在の世界最長値は未確認。[原著 §3 Question 3直後](https://arxiv.org/html/1507.02581#S3) · [Fici–Puzynina, Problem 21](https://arxiv.org/html/2207.09937v2#S5.SS1)

| 証人 | 周期 | 検算した（開始位置、周期）の組 | 違反件数 |
|---|---|---:|---:|
| [長さ3,749](08-word-3749.txt) | 3〜1,249 | 2,334,384 | 0 |
| [長さ3,218](08-word-3218.txt) | 3〜1,072 | 1,718,955 | 0 |

各位置から連続して長さが等しい3ブロックを取る。二文字では、各ブロックの b の個数が一致すれば、a の個数も一致する。探索は末尾に生じる違反を接頭辞の個数から検出し、C++検算は文字ごとの個数をスライド更新する。独立のPython検算は保存した語の実際の各ブロックに対して b を直接数えた。長さ3,749の探索では長さ2,143の中間語の左右を逆にして接尾部を作り直した。検査境界とSHA-256は[3,749の検算](08-extra-result.json)と[3,218の検算](08-result.json)に記録した。

### 後続資料の確認

2026年11月26日に、英語で “abelian cubes”, “period at least 3”, “length 2500”, “binary infinite word” と異なる長さの組み合わせ、フランス語で “cubes abéliens”, “période 3”, “longueur 2500”、日本語で「二元語／二進語・アーベル立方・周期3・2500」を検索した。原著DOIの被引用リストも調べ、OpenAlexのクエリが返した18件、Semantic Scholarの14件（重複あり）の題名を確認した。Rosenfeldの2017年博士論文Problem 3.6は同じ2,500を報告している。関連するRaoらの別稿は三元語の平方、2026年Filimonova–Puzynina稿は置換語の周期性を扱う。Workshopでの湯山稿は特定の四文字固定点の二元化を排除する。調べた範囲で今回より長い同条件の構成や無限構成は見つからなかった。未収録文献の有無と初出は未確認。[博士論文 §3.1](https://www.lirmm.fr/~mrosenfeld/Thesis.pdf) · [Rao–Rosenfeldの別稿](https://arxiv.org/abs/1511.05875) · [Filimonova–Puzynina](https://arxiv.org/abs/2605.30306) · [湯山稿](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/ccss-binary-images-ja.pdf) · [OpenAlex被引用一覧](https://api.openalex.org/works?filter=cites:W2963924785&select=title,publication_year,doi&per_page=100) · [Semantic Scholar被引用一覧](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1090/mcom/3085/citations?fields=title,year,url,externalIds&limit=100)

### 検算・再生成

このディレクトリから実行する。検算にはPython 3.9以降だけを使う。

```sh
python3 verify_08.py 08-word-3749.txt
python3 verify_08.py 08-word-3218.txt
```

以下の探索は分岐を選ぶ順序を乱数種で固定する。新たに展開した接頭辞の個数を計算予算とし、そこで最長の証人を書き出す。

```sh
workdir=$(mktemp -d)
c++ -std=c++17 -O3 finite_words.cpp -o "$workdir/search"
"$workdir/search" 8 - 0 4000 10000000 17 "$workdir/3218"
cmp "$workdir/3218" 08-word-3218.txt
"$workdir/search" 8 - 0 2501 10000000 20261126 "$workdir/2004"
"$workdir/search" 8 "$workdir/2004" 384 3000 30000000 937 "$workdir/2143"
python3 -c 'from pathlib import Path; import sys; Path(sys.argv[2]).write_text(Path(sys.argv[1]).read_text().strip()[::-1]+"\n")' "$workdir/2143" "$workdir/reversed"
"$workdir/search" 8 "$workdir/reversed" 256 5000 20000000 400 "$workdir/3749"
cmp "$workdir/3749" 08-word-3749.txt
```

## 05 二つの4文字置換語

Workshop定理1は二つの指定された固定点の全因子で、幅30以下のFIFO証拠を排除した。[公開短報](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/shuffle-bounded-width.pdf)と同じ長さ160の因子グラフを使い、幅31で到達状態を尽くした。空キューへの完了は両方で0。従ってこの二つの固定点では、長さによらず幅31以下の証拠を排除できる。一般の4文字回避語の存在は未解決。[Bulteau–Jugé–Vialette §5](https://monge.univ-eiffel.fr/~juge/papers/tcs2023.pdf)

| 固定点 | 商グラフの頂点／辺 | 幅30の公表状態数 | 幅31の処理済み全状態数 |
|---|---:|---:|---:|
| 第1 | 1,059／1,065 | 87,304,679 | 142,306,503 |
| 第2 | 1,383／1,391 | 99,845,132 | 147,699,581 |

[公式グラフ生成](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/build_shuffle_quotient.py)と[公式検証コード](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/verify_shuffle_width_quotient.cpp)で、幅の入力上限30を31、ハッシュ表指数の上限27を28に変えて実行した。幅31の番兵は64ビット整数の第62ビットで表せる。第31文字で追加を停止するため64ビットシフトを要しない。独立実装は高位側にキュー先頭を置き、将来経路のラベルを最初に長さ61までビットマスクとして列挙する。各キューについて、各文字が原短報の先読み期限内に取り出せる経路が少なくとも一つあるときだけ状態を残す。文脈グラフは固定点の全実因子を含むので、完了が皆無なら実語でも完了できない。独立生成したグラフの全バイト・独立閉包の状態数は公式コードの結果と一致した。[両実装の結果](05-result.json)

```sh
workdir=$(mktemp -d)
c++ -std=c++17 -O3 width_check.cpp -o "$workdir/width"
for id in 1 2; do
  python3 width_graph.py "$id" "$workdir/graph"
  "$workdir/width" "$workdir/graph" 31 28
done
```

## 06 Mäkelä の三文字語

[Keränenの公開語](https://www.algebra.fi/keranen/research/web110117/aa2f15796_aa2f25379_aa2fr1928%2BMore.html)（長さ25,379、ラベル aa2f25379）を全開始・全半長2以上で検算した。語に改行LFを一つ付けたSHA-256は `7bdc96f0e801ba3686ec3809937dc1639fc5b127e70e54b011cfb8d7b2270aa0`。両端とも1文字も直接追加できない。片端から8字・32字だけを取り除いて延長をすべて試しても、公表値を超えなかった。片端128字・512字の除去後は各方向4万接頭辞の予算に達した。さらに任意の位置における「挿入字数、削除字数」が (1,0), (2,1), (2,0), (3,2) の局所編集を調べ、候補76,140、228,411、228,420、685,206通り（同一語に至る位置の重複を含む）をすべて棄却した。公表下界は25,379のままで、残る選択肢に大きい内部ブロックの置換がある。[Mäkelä本人の問題1](https://algebra.fi/keranen/ias2002/NewAbelianSquare-FreeDT0L-LanguagesOver4Letters.html)

再現には公開ページを入力として `python3 extract_06.py PAGE.html "$workdir/original" "$workdir/reversed"` で前向き・逆向きの語を抽出する。上の `search` へ問題番号6、元語、削る長さ（0,8,32,128,512）、目標25380、予算40000、乱数種20261126、出力先を渡す。局所編集は `c++ -std=c++17 -O3 splice_word.cpp -o "$workdir/splice"` でコンパイルし、元語・挿入字数・削除字数・出力先を順に渡す。

## 07 二進語の平方数

7個のrunすべての長さを1〜4とした16,384組について、全ての部分語の左右半分を並べ替えて比較し、文字列として異なる平方だけを数えた。文字交換で先頭の文字を a に固定した。全語が一般予想の下界を少なくとも1超えた。連続5 runの3個の窓に短報の補題1を適用し、定数文字の平方を加えた和集合もこの有限範囲では下界を満たした。[短報定理1・補題1](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/six-runs-abelian-squares.pdf) · [一般予想1](https://arxiv.org/html/2604.23188v1#S1)

run長 (6,3,1,1,7,3,7) では、語長28に対しこの数え方で確保する平方は6個で、必要な7個に届かない。実際には19個の平方を含む。7 runの一般証明へ進むには補題の3窓で拾わない平方を数える必要がある。全入力・この例の検算は `python3 seven_runs.py` で再現できる。[計算結果](07-result.json)
