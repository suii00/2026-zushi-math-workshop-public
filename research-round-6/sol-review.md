# 第6巡の独立査読　問題05と04

2026年11月27日。問題05では、公開短報の二つの固定点で、全因子・全長について幅31以下のFIFO証拠を排除する閉包証書を再生した。問題04では、受理済みの137,116状態の証人族のうち、旧署名が全零のクラスを755種へ分ける計算を別の合法手DPで確認した。従って同じDFA条件で下界は137,870。今回照合した既報だけを前提に、両方の新しい数値を3行以内で導く経路は見つからなかった。[問題05の公開短報](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/shuffle-bounded-width.pdf)・[問題04の公開短報](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)

## 問題05　幅30から31へ

短報 p.1 の定理1は、同じ二つの種語から法4の平行移動で作った長さ35・37の置換の、文字0からの固定点を対象とする。任意の非空連続因子について、空から読み始めて空へ戻る実行を扱う。入力文字を末尾に追加する手は常に選べ、先頭と一致するときは取出しも選べる。幅は途中の最大キュー長。今回変えたのはこの上限の30から31への引上げである。照合PDFのSHA-256は `92f0dfde19cefadce15f3bb61c1a5296baa12a757f805167b496871e18b79cbb`。[公開短報 pp.1–3](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/shuffle-bounded-width.pdf)

3行で直接導くために、次の経路を検討した。

- 幅に関する単調性から従うのは幅30以下への制限である。幅31では長さ30での追加が新たに可能になり、既存キューの各取出し期限も1遅くなる。短報の補題1は任意の幅で使えるが、結論には指定幅での閉包に完了がないという前提がある。掲載の到達状態数と完了なしの計算は30であり、31の前提を新たに確認する必要がある。短報 p.3 も幅31への推論を留保している。[公開短報 pp.2–3](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/shuffle-bounded-width.pdf#page=2)
- 文字の平行移動または置換内の一致を使う経路も確認した。平行移動は各遷移と幅を保存し、置換の一様性と再出現は文脈グラフへの埋込みを与える。いずれからも幅31の追加を幅30の実行へ変換する規則は得られなかった。[公開短報 pp.1–2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/shuffle-bounded-width.pdf)
- Buss–Soltys §2 の待ち行列判定と He–Post 命題2.1のバッファ再帰は遷移の根拠になる。He–Post の主要定理と §5 は有限語の個数、Bulteau–Jugé–Vialette 定理1は6文字での存在、同 §5 の4文字は予想を扱う。Guégan–Ochem の結果は7文字の存在を与える。これらに二つの指定固定点に対する幅31の排除を与える結果は確認できなかった。[Buss–Soltys §2](https://arxiv.org/pdf/1211.7161v1#page=5)・[He–Post §§2, 5](https://arxiv.org/html/2512.12077v1)・[Bulteau–Jugé–Vialette 定理1・§5](https://monge.univ-eiffel.fr/~juge/papers/tcs2023.pdf)・[Guégan–Ochem](https://archive.numdam.org/articles/10.1051/ita/2016007/)

リポジトリ内の第1巡の計算を既知の前提に含めるなら、主張自体は次の3行で従う。第6巡で増えた証拠は、完了なしという探索の報告を、生成器と独立に受理・棄却できる幅31の保存証書で確認したことである。第4巡に保存された同種の証書は幅7までだった。[第1巡の計算と結論](../research-round-1/05-08/README.md)・[第4巡の証書](../research-round-4/words/README.md)

1. 公開短報の補題1と先読みの議論は、完全な因子グラフの幅 `K` の閉包に完了がなければ、固定点の全因子がその幅の証拠を持たないことを示す。[公開短報 p.2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/shuffle-bounded-width.pdf#page=2)
2. 第1巡では同じグラフの `K=31` の探索が両固定点で完了し、どちらも空への遷移が皆無と二実装で報告された。[第1巡の計算ログ](../research-round-1/05-08/05-result.json)
3. この計算を受け入れれば、補題1により両固定点で全因子の幅31以下の証拠が排除される。

公開PDFの種語を使い、各置換の第4反復全体から161文字窓を直接集めた。第2・第3反復の隣接対は両方で12種類で一致する。第1反復に全4文字が現れ、隣接対の次世代は像の内部と境界で決まるので、ここで隣接対集合が安定する。任意の161文字窓は、第2世代の隣り合う二ブロック以下に入り、そのブロック対はすべて第4反復に現れる。従って窓の全列挙を使える。得られた161文字因子の個数は4,260と5,564。先頭文字を0にそろえたグラフの頂点・辺は1,059／1,065、1,383／1,391で、両方のSHA-256が再生器の値と一致した。各像に0が入るため任意の因子が再出現し、先頭付近の因子にも160文字の左文脈を取れる。[直接生成コード](shuffle/sol_graph.py)・[検算ログ](shuffle/sol-graph.log)・[再生器](shuffle/replay.py)

再生中、分岐文脈を外した部分が非巡回であることを確認し、全辺から初期の一文字追加を入れ、各キューの追加・取出しを両方検査した。現在長を `n`、旧キューの文字の順位と将来位置を0始まりで `j,t` とすると、取出し直前の長さは `n+t−2j`。従って `t≤31−n+2j` が必要で、将来61文字の全経路で最左照合がこの条件に失敗するときだけ候補を捨ててよい。実際の完了は、最初に空へ戻るまでの各キューでこの必要条件を満たす。よって、仮に実語上の完了があれば最後の取出しで検査器が棄却する。二証書の検査はそれぞれ142,306,503／147,699,581状態、203,199,491／208,350,673遷移で成功した。小さい例での必要キュー欠損、空への取出し、分岐で覆えない閉路もそれぞれ棄却された。`python3 research-round-6/shuffle/replay.py --regenerate` で、別の順方向探索から生成した証書も両方で保存証書とバイト単位で一致した。[閉包検査](shuffle/check_cuts.cpp)・[再生ログ](shuffle/replay.log)・[証書の説明](shuffle/certificate.md)

両固定点に対する具体的な閉包判定はC++で確認した。Leanの一般補題は期限の必要性と不変量を使う議論を扱う。幅32以上および幅無制限の場合は残る。[Leanの補題](shuffle/FIFOSoundness.lean)

## 問題04　137,116状態から137,870状態へ

短報 p.1 のゲームは全体で共有する1回のパスを持ち、全零ではパス不可。p.2 付録A定理2の機械は、三山の二進表示の各列を固定順の三ビットとして同期して上位から読み、任意の正の共通幅と余分な先頭零列を許した上で、パス未使用の必敗性を判定する。短報の14,172と受理済みの137,116、本件の137,870は同じ機械の下界。照合PDFのSHA-256は `e9c3fe65bfe40cfc834e3642d834f721a2ebfad7aa6ec71e7a488640ca5dafb9`。[公開短報 pp.1–2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)・[受理済みの証人族](../research-round-4/pass/large-handoff.md)

3行で直接導くために検討した経路は次のとおり。

- 短報の14,172は接尾辞長2の非空マスクの種類数。座標交換や接尾辞長0〜3による分割は受理済みの証人族に既に入る。その137,116という総数や署名の順位は、長さ4で旧全零クラスが何種類に分かれるかを与えない。長さ4だけの種類数が分かっても、旧全零クラスとの共通部分には追加の情報が要る。[公開短報 pp.2–3](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)・[第4巡の独立査読](../research-round-4/pass/sol-final.md)
- Hirsch 定理3.1と短報のmex再帰、Morrison–Friedman–Landsberg の合法手の再帰は個々の真偽を計算する経路である。Askgaard 定理1.6は仮定を満たす列の加法周期を扱う。Carret §3の部分的なsplit sumの結果や Larsson–Manabe–Miyadera の減算集合を制限したゲームからも、この旧クラスに対する755種の共通接尾辞を与える結果は確認できなかった。[Hirsch §3](https://arxiv.org/html/2010.10643#S3)・[Morrison–Friedman–Landsberg](https://arxiv.org/pdf/1204.3222)・[Askgaard 定理1.6](https://arxiv.org/html/1902.06299)・[Carret §3](https://arxiv.org/html/2608.14230v1#S3)・[Larsson–Manabe–Miyadera](https://arxiv.org/abs/2605.14321)

独立計算は順序付きの `[0,1024)³` を辞書順に処理する。通常手の行先はすべて先行し、パスで勝つ条件は非終局かつ通常Nimの排他的論理和が0。先行する必敗局面の有無を各座標方向で記録し、合法手で必敗に届かない局面だけを必敗にする。第3座標の同じ直線上に必敗が一つ出たら、以降はそこへ動ける。二変数mex表および既存のビットマスク生成器を呼ばずに915,126局面を得た。各座標が64未満の8列接頭辞に対し、長さ0〜3の全接尾辞を拒否するものは243,622本。その長さ4の受理接尾辞集合は755種で、保存された755本から独立に得た集合と全件一致した。例えば `(0,0,2)` は4列でも空、`(3,10,13)` は三つの4ビット値が `(15,15,0)` の接尾辞だけを受理する。[独立DP](pass/sol_zero_class.cpp)・[検算ログ](pass/sol-zero-class.log)・[保存証人](pass/zero_class.txt)

新しい755種の検算を前提にすれば、下界の導出は次の3行で足りる。

1. 受理済みの137,116本から、長さ0〜3への応答が全零の旧代表1本を外す。同じ短い署名を持つ他の旧代表は3列の接尾辞を一つ以上受理する。[旧証人族の構成](../research-round-4/pass/large_witnesses.py)・[旧下界の独立査読](../research-round-4/pass/sol-final.md)
2. 全零のクラスから長さ4への応答が相異なる755本を入れる。新しい2本は4列で、新旧の2本は0〜3列で区別できる。[755種の独立検算](pass/sol-zero-class.log)
3. 共通接尾辞で区別できる同じ長さの接頭辞は異なるDFA状態に達する。従って必要状態数は `137116−1+755=137870` 以上。[公開短報 付録A定理2の証明](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)・[Leanでの合成補題](pass/FourRefinement.lean)

この検算の対象は旧全零クラスの755種である。別途保存されたビルドログには、具体的な755本を含む最終定理 `PassNim.Large.bound137870` のカーネル検証がある。他クラスを合わせた別計算の139,820については、この査読では追試していない。DFAの存在と最小状態数は残る。両問題の既報調査の範囲は上記の原典と公開語を使った検索であり、未収録の文献まで含む初出性は未確認。[Leanのビルドログ](pass/lean-build.log)・[他クラスを含む探索ログ](pass/four-columns.log)
