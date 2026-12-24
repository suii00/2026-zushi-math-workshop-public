# 問題04　137,116状態を既報と照合した範囲

2026年11月26日、パス付き三山Nimについて、順序を固定した三山の二進表現を上位桁から読む有限状態の下界を調べた。公表値14,172、リポジトリ第2巡の107,644と今回の137,116ではゲーム・入力規約は共通する。第3巡および第4巡前半の14,286は第2巡の数値の直接の帰結である。[公表短報p.2・付録A定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)・[第2巡](../../research-round-2/games-sequences/report.md)・[14,286のSol査読](sol-review.md)

照合した公開短報は2026年11月14日付で、取得PDFのSHA-256は `e9c3fe65bfe40cfc834e3642d834f721a2ebfad7aa6ec71e7a488640ca5dafb9`。p.1を合法手、p.2付録A定理2を入力規約・下界の出典とした。

| 調査先・検索語 | 照合結果 |
|---|---|
| 問題04の公開ページ、成果一覧、短報付録A | 付録A定理2の公表値は14,172。掲載された2列の接尾辞の集計から、長さ3との組合せの各内訳は読み取れない。[問題04](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/nim-with-pass/)・[成果一覧](https://zushi-math-workshop.hora-algebra.chatgpt.site/outcomes/)・[短報](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2) |
| リポジトリの第1〜3巡、旧マスクの座標交換、空マスク、接尾辞の長さ別の既存集計 | 既存の最強値107,644には、各座標0〜255の全順序が入っていた。第2巡の長さ3単独の個数は53,968。旧73ビットと新512ビットがどの接頭辞で同時に得られるかは追加計算を要した。別セッションのSolは、局所的な1組から107,645までを3行で導き、137,116の導出には追加の集計を用いた。[第2巡コード](../../research-round-2/games-sequences/pass_states.py)・[3行の検討と全件の独立検算](sol-refinement.md) |
| `"Nim with a pass" binary automaton lower bound P-positions finite automata three heaps 14172 137116`、`"Nim with a pass" binary automaton lower bound 107644 Myhill Nerode three heaps`、`"パス付き Nim" オートマトン 状態数 下界 137116 14,172` | 見つかった2018年のChanほかの結果は山の高さが最大4の必敗局面、2020年のHirschはパスを持つゲームの演算を扱う。2026年5月のLarsson・Manabe・Miyaderaは減算Nimを解き、通常のパス付き三山Nimの必敗局面の公式を未解決としている。これらの取得部分に、上記入力の137,116以上という下界は見当たらなかった。[Chanほか](https://doi.org/10.1016/j.dam.2018.03.025)・[Hirsch](https://arxiv.org/abs/2010.10643)・[Larssonほか](https://arxiv.org/abs/2605.14321) |
| `"Nim with a pass" "split" August 2026 arxiv three heaps finite automaton state automata regular automatic binary language Nim pass` | Carretの第3節を確認。定理6は正の二山に対するsplit value、定理7は単位の山を追加した場合を扱う。全文を `automaton` で検索して一致はなかった。[Carret, §3](https://arxiv.org/html/2608.14230v1#S3) |

この調査で確認した既報には137,116を与える定理は見つからなかった。未収録の文献や未公表の計算まで含む初出性は未確認。
