/skill siege-workflow
# 問題13〜16（グラフ・幾何）: 原典の「脇の問い」を発掘して答える
フォルダ名: `side-questions-graphs-geometry`。Ultramath・Web検索とも使用可。

## 対象と原典
- 13 Fool's Solitaire: 非自明な連結グラフで、初期穴を選んで終局に独立数の半分以上の駒を残せるか。原典 REGS Problem 2（https://dwest.web.illinois.edu/regs/foolsol.html ）、Beeler–Rodriguez (Involve 2012)、Loeb–Wise、Beeler–Gray らのペグソリティア文献の未解決問題一覧。https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/
- 14 Good edge-labeling: 最短閉路長5以上の平面グラフは good edge-labeling を持つか。原典 Araújo–Cohen–Giroire–Havet (DAM 2012) Problem 34 と同論文の他の Problem・Conjecture 全て、Bode–Farzad–Theis、Mehrabian らの後続。https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/good-edge-labeling/
- 15 平衡直線: 任意の有限点集合に、両側の点数差が100以下の決定直線（2点以上を通る直線）があるか。原典 B. Green, 100 open problems, Problem 75、Kupitz–Perles、Pach–Pinchasi、Pinchasi、arXiv:2506.00224 §6.3。https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/balanced-lines/
- 16 立方体と正四面体の1段階 refolding: 等面積の立方体と正四面体に共通の展開図はあるか。原典 Chung–Demaine ら (J. Inf. Process. 33, 2025) §1 と結語の未解決問題、Shirakawa–Horiyama–Uehara の近似構成、Demaine–O'Rourke の関連する未解決問題。https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/cube-tetrahedron/

## 既に分かっていること（再計算は不要）
- 13: 直径6以下の木では証明済み。「残る駒 ≥ 現在の駒 − 3×(占有グラフの最小頂点被覆)」は公開済み。
- 14: 「二頂点同時指定」の強化には反例あり（既報性未確定）。小さいパッチの接合では反例が出ていない。
- 15: 公表21点例（最小差2）の剛性・変形を調べたが、差3以上の新しい配置は得ていない。123点で差3以上という著者発表がある。
- 16: 有理角の境界を持つ共通展開図は排除済み（公開短報 rational-angle-unfolding.pdf）。

## 特に検討してほしい方向（例であり、限定ではない）
- 14: 同論文の他の Problem（計算量、critical graph の密度、特定のグラフ族）で、既知の構造定理（放電法、マッチングカット、平均次数の上界）に載るもの。
- 15: 「差 ≤ c」の c を点数 n の関数に緩めた版（o(n)、O(√n)、O(log n) など）や、一般の位置・凸位置・格子点など族を限った版で、既存の定理（Pach–Pinchasi、Sylvester–Gallai型、交差数・k-set の評価）から出るもの。逆向きに、差の下界を伸ばす無限族の構成。
- 13: グラフ族を限った版（木、二部グラフ、直積、超立方体など）で文献に明記された問い。
- 16: 展開図の族を限った不可能性（凸、辺展開、格子多角形、有限個の有理角）や Dehn 不変量型の不変量で言える範囲。

## 目的（全問共通）
ずしフェス数学Workshop（問題一覧 https://zushi-math-workshop.hora-algebra.chatgpt.site/ ）の問題のうち下記の数問について、**本体の予想を解くのではなく、原典・後続文献に明記された「脇の問い」に短い証明で答える**成果を探す。

見本は同Workshop問題10の成果（https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gpf-no-linear-bound.pdf ）。本体の予想（GPF-Tribonacciの最終周期性）は未解決のまま、原著 Back–Caragiu (2010) §3 式(8) の「一様な線形上界 L はあるか」という脇の問いに否定的に答えた。型は次の3点。
1. 的: 原典に文として書かれた問い・予想・remark（「一様な上界はあるか」「無限個の n で成り立つか」「この構成は延長できるか」など、量化が緩い問い）。
2. 分離: 制御しにくい量（そこでは gpf の商）を先に指定して、問題を線形・有限・局所な条件に落とす。
3. 既知の大定理に載せる: Green–Tao–Ziegler の素数線形形式定理のような、その分野の重い既知定理を黒箱として1回使う。証明は数ページ。

これまで各問で10巡の探索を行ったが、得られたのは計算による数値更新（DFA状態数の下界、探索幅の排除、表の延長）ばかりで、この型の成果は出ていない。**計算値の更新・表の延長・データに基づく予想は今回の成果に数えない。**

## 進め方
第1段（発掘）: 各問について原典と主要な後続文献（引用している論文、zbMATH・arXivで辿れるもの）を実際に読み、明記された問い・予想・remark・「we do not know」を**漏れなく**列挙する。各項目に「短い原文の引用（15語以内）・所在（節・ページ・式番号）・現在の解決状況と根拠・量化の形」を付ける。本体の予想そのものも1項目として入れる。
第2段（選別）: 各項目を「(a) 弱い量化・一様性・無限個存在・漸近など、既知定理に載る見込み」「(b) 反例が小さい計算で見つかる見込み」「(c) 既に解決済みか、既知結果から3行で出る」「(d) 本体と同等に難しい」に分類し、(a)(b) を見込みの高い順に並べる。原典に無い問いでも、原典の文から一段だけ弱めた自然な命題（例: 全ての n → 無限個の n、決定的構成 → 存在）は「派生」と明示して候補に入れてよい。
第3段（攻略）: 上位の候補を順に攻める。証明・反例は完全に書き、使う既知定理は出典（定理番号）と仮定の照合を付ける。小さい例での数値検算を添える。
第4段（査読）: 得た主張ごとに、独立した読み手に「既知結果から3行で導けないか」「量化と仮定が原文の問いと一致するか」を点検させる。

## 成果物
`research/<フォルダ名>/` に次を置き、同じ内容の要約をチャットに書く。
- `questions.md`: 第1・2段の全項目の表（問題番号｜原文引用｜所在｜状況｜分類｜見込み）。
- `proof.md`: 攻略した各候補について、Status行（PROVED / REFUTED / NOT YET）、原文の問い、定理文、完全な証明、使った既知定理の出典、検算、残る穴。
- 失敗した候補は、試した経路と破れた箇所を1〜3行で残す。

## 合格条件
- 原典に明記された問い（または明示した派生）への、証明または反例つきの解答が1件以上あり、ledger gate が PROVED または REFUTED を返す。あるいは、
- それが出ない場合、`questions.md` が全問で完成し、上位3候補それぞれに「どの補題が欠けているか」が特定されている。

## 停止条件
- 攻略は候補ごとに方針切り替え3回まで、全体で上位5候補まで。それで決着しなければ最も強い部分結果と正確な穴を記録して止まる。
- 文献が入手できない原典は「未入手」と書き、内容を推測で埋めない。

## やってはいけないこと
- 新規性を断定しない。「照合した文献の範囲では未見」と書き、照合した検索語と文献を列挙する。
- 証明の穴を「明らか」で埋めない。未証明の箇所は NOT YET と書く。
- 計算で確認しただけの主張を定理と書かない。
- 外部への書き込み（GitHub のPR・issue、他サービスへの投稿、メール送信）をしない。提出・公開は依頼者が行う。
- このプロジェクトの既存チャットや既存ファイルを変更・削除しない。新しいファイルは `research/` の下にだけ作る。
