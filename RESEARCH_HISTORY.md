# 初期の研究記録（2026年11月〜12月上旬）

[研究ノートの目次](README.md)に以前掲載していた記録を、当時の検証範囲とともに残した。数値や「未解決」「保留」の記述は各記事の執筆時点のもの。「査読」には AI による点検を含む。その後の更新は[研究記録](NOTES.md)を参照。

## 2026年12月7〜8日　Deep Sprint（問題14・13・04/02）と Lean 4.36 形式化

[RESEARCH_PLAN.md §8.2](RESEARCH_PLAN.md) に従い、問題14（[sprint-p14/](sprint-p14/sprint_report.md), [sprint-p14-d3/](sprint-p14-d3/sprint_report.md)）、問題13（[sprint-p13/](sprint-p13/sprint_report.md)）、問題04／02（[sprint-p04-p02/](sprint-p04-p02/sprint_report.md)）の Deep Sprint と Lean 4.36（Mathlib 非依存・`sorry` ゼロ・標準公理のみ）での形式化を実施した。

- **注意（既報性・新規性の扱い）**: 下記の文献照合は AI サブエージェントによる検索結果にとどまるため、本リポジトリ規約に従い、人手による原典・先行研究の照合が完了するまで **新規性の主張は留保** している（特に問題13の全木定理などは自然な命題であり、既報の有無を人の目で確認する必要がある）。

- **問題13（Fool's Solitaire）**:
  - **全木定理を Lean 4.36 で機械検証完了**（[lean/problem13-all-trees/](lean/problem13-all-trees/AllTrees.lean)）。$n \ge 2$ のすべての木 $T$（直径制限なし）について $\mathrm{Fs}(T) \ge \lceil(\alpha(T)+1)/2\rceil > \alpha(T)/2$、`edge_sum_conj`（$\mathrm{Fs}(T,u)+\mathrm{Fs}(T,v)\ge\alpha(T)$）、`(L1)` 系を含む 5 命題同時強帰納法を `lean_build`・`lean_verify`・§8.3 監査で完全証明した。
  - 自然言語・§8.3 監査ベースで、**全連結単閉路グラフ定理**（[proof_unicyclic_cactus.md](sprint-p13/proof_unicyclic_cactus.md)）、**葉ブロック還元定理**（[proof_block_cut_reduction.md](sprint-p13/proof_block_cut_reduction.md)）、2 連結二部グラフの非 SHW 3 無限族（[proof_2conn_bip_and_delta3.md](sprint-p13/proof_2conn_bip_and_delta3.md)）を証明し、30 万超グラフの精密探索で反例ゼロを確認した（[sprint_report.md](sprint-p13/sprint_report.md)）。一般グラフに対する REGS Problem 2 自体は依然未解決。
- **問題14（内周 $\ge 5$ の平面グラフと good edge-labeling）**:
  - 一般の 1-island カット還元定理群（`Lemma 3`, `Leaf-Boundary Island Lemma`, `Edge-Split Lemma 3B`, `Lemma 3C`, `Type-2 Absorption` ＋非誘導反例定理、`5-Band Edge-Split Type-2 Absorption` の計 6 定理＋反例定理）を **Lean 4.36 で形式化・完全検証**（[lean/problem14-cut-reductions/](lean/problem14-cut-reductions/EdgeSplitType2.lean)）。
  - 10 万超グラフの探索で反例ゼロ（MC-free 実例 `SphereRing(2,0)` 構成）。$\delta(G) \ge 3$ についてはカット定理 `Candidate A`（本スプリントで証明・形式化）、$7^+$ 面放電ルール補正、`B1-strong`・`R16b`・`R17`・`C1`・`Gap 4` 中立隣接枝・`Gap 2` 主要族などの可約性を C++ 上で有限平面弦集合×非交差分割の列挙により検査した（各配置の検査は C++ 実装であり単頂点ピンチのみ検査；`AdvG1` 等は乱数 $G_1$ でのチェッカー健全性試験で網羅検証ではない）。一方で、未修正 $G_1$ 上の局所カットを阻む **Black-Box No-Go 定理** を証明し、**現手法では届かない残余 3 サブケース** を特定した（放電法は最後の配置が閉じるまで未証明・OPEN：[sprint-p14/sprint_report.md](sprint-p14/sprint_report.md)・[sprint-p14-d3/proof_delta3_complete.md](sprint-p14-d3/proof_delta3_complete.md)・[sprint-p14-d3/sprint_report.md](sprint-p14-d3/sprint_report.md)）。
- **問題04／02（非正則性）**:
  - 無条件の非正則性は 2026年12月現在も未解決。P04 の行 9 周期 10 公式（Low–Chan 2015 が無証明で述べていたリスト）に対する **記述・Lean 4.36 帰納証明**（`PassRow9.lean`）、行奇周期素数冪からの DFA 状態数下界 $p^\alpha \le Q_{\mathrm{LSB}}$（`RowPeriodLB.lean`）、`PassSlenderRay.lean` 等を含む全 7 モジュールを構築・検証した（[sprint-p04-p02/lean/](sprint-p04-p02/lean/lakefile.toml)・[sprint-p04-p02/sprint_report.md](sprint-p04-p02/sprint_report.md)）。計算上は P04 が P02 を大きくリード（$b=77$ で奇周期 $u_{77}=3^3\cdot 5^3$、`b=64` で post-onset 指示集合数 `4,117`）し、残余障壁である $[0,a)^2$ greedy-mex / Maya dipole スペクトル構造を特定した。

## 2026年11月27日　第6〜9巡

第7〜9巡では15問を各3回調べた。パス付き三山Nimの状態数下界は140,213、二つの指定無限語について排除したFIFO幅は33になった。[全45試行と次の一手](NOTES.md)・[問題04の1ページ](research-round-9/pass/handoff.pdf)・[問題05の1ページ](research-round-9/words/handoff.pdf)

第6巡では対象15問を一周し、問題04の状態数を137,870に更新した。問題05の既存の幅31の計算には、独立に再生できる証書を付けた。[15問の試行、証拠、再開点](NOTES.md)

## 2026年11月27日　SetNimの予想2を検証

問題01の参考文献にあるKadam–Dufour–Heubachの予想2は、不変ベクトルを著者の用法どおり非零と読むと、5山の完全二部グラフで反証できる。縮約前には不変ベクトルがあり、両端を取り除くと非零不変ベクトルを持たない通常の三山Nimが残る。元のLean証明と二つの具体的な縮約をMacで再検査した。1996年の懸垂に関する系6.3からの直接の帰結として記録する。六山Circular Nimの分類は未解決である。[原典・証明・既報の照合](research-round-5/setnim-conjecture2/AUDIT.md)・[予想2と脚注6](https://arxiv.org/pdf/2604.02587v1#page=29)・[系6.3](https://www.ms.uky.edu/~jrge/Papers/Simplicial_Nim.pdf#page=18)

## 2026年11月26日の研究状況

**第4巡で13問を再探索し、問題04の公表下界を14,172状態から137,116状態に更新した。依頼者が原典との対応を確認し、等級Bを確定した。** 問題01・08は判定保留、10は対象外。問題03では二山がともに255以下の全32,896対を調べ、原著の例 $(3,4)$ を除く全対に補完値を見つけた。問題12では、同じブロックが2回続いたときに、その長さがVan Eck数列に現れる十分条件と、初出に必要な条件をLeanで証明した。[第4巡の記録](NOTES.md#2026-11-26第4巡の再開点)・[03・09・11・12の証拠](research-round-4/games/README.md)・[13〜16の証拠](research-round-4/geometry/README.md)

前巡では問題10を除く15問すべてを調べた。問題01の予想5への反例と、問題08の長さ3,749の有限例は依頼者が引き続き判定を保留している。[前巡の15問と再開点](NOTES.md#2026-11-26第3巡で対象15問を一周)・[研究計画](RESEARCH_PLAN.md)

- **問題04　パス付き三山Nim。** 三山の二進表示を同じ長さにそろえ、先頭の零列を許し、上位桁から同時に読む。この条件で必敗局面を判定する任意の有限オートマトンは **137,116状態以上** を必要とする。原典の付録A定理2より122,944状態、以前のリポジトリ内の計算より29,472状態強い。ローカルのLean 4.35.0でゲームの合法手から最終定理を証明し、別実装で27,331,964判定が一致した。有限オートマトンの存在自体は未解決。[原典の定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)・[1ページ要約](research-round-4/pass/large-handoff.pdf)・[証明と証書ZIP](research-round-4/pass/README.md)・[Solの最終査読](research-round-4/pass/sol-final.md)
- **問題01の六山全体**。奇数総数で初めて必敗局面が現れるのは総数19で、該当する48局面は対称性を除くと5種類ある。そのうち4種類から必敗局面の無限族が得られた。例えば $(1,4,1,5+t,1,7+t)$ は、非負整数 $t$ を4で割った余りが0または1のときに限って必敗となる。有限検査への還元と19,200件の勝敗再帰をLeanで検証し、任意の $t$ への帰納を独立に査読した。[5種類の勝敗条件と証明](research-round-3/games/01/proof.md)・[独立査読](research-round-3/games/01/independent-review.md)

- **問題01**では、三山部分ゲームに関するBorosらの予想5の周期部分に反例がある。偶数端24で予想される周期は32だが、すべての整数 $t\ge0$ について $c=508+96t$ と $c+32$ の欠損はそれぞれ2と6になる。独立した再計算とLeanの証明では、実際の最小周期は96、開始点は410。SolとFableが原典の周期部分に対する反証を査読した。六山全体の必敗局面分類と、十分大きい右端での一般の偶数性は今回の反証では決まらない。[1ページの要約](research-round-1/01-proof/handoff.pdf)・[Fableの査読と追加検証](research-round-1/01-proof/fable-review.md)・[原典 §3.3.4](https://arxiv.org/pdf/1504.06926v2#page=17)
- **問題08**では、周期3以上のアーベル立方を含まない長さ3,749の二進語を、Lean 4と独立した全数検算で確認した。原著の有限例2,500文字からの改善は1,249文字。無限語の存在と最長値は未確定。[1ページの要約](research-round-1/08-proof/finite-bound.pdf)・[原典 p.3053](https://hal.science/lirmm-04659496v1/file/Rao2016.pdf#page=4)
- **問題02　Gale’s Nim。** 公表下界は1,048,576状態。候補 **1,535,997** について、Open Math OSが計算した最大山1,023の勝敗表をMacでも最初から生成し、全代表の識別を再現した。幅6の代表をすべて採用したときの **2,718,472** も同じ条件の外部計算で再現できた。Leanでは最大山15の整列済み全3,876局面で圧縮表とゲームの勝敗が一致することを証明した。OS原版の全279モジュールはMacでも再ビルドでき、別のLean証明でも同じ結論を得た。最大山31は一部の検証にとどまる。全1,535,997接頭辞の相異性と完成語の正規性は前巡に形式化済みで、大きな表から接頭辞どうしの実際の勝敗差を導く部分が残る。ローカルでゲーム規則から証明したDFA下界は **75状態**。[OSの証書と検査記録](research-round-4/gale/os-round4.md)・[数値の独立再計算](research-round-4/gale/numerical-replay.md)・[75状態の証明とビルド](research-round-4/gale/clique/README.md)・[1,535,997個の名簿](research-round-3/gale/encoding/README.md)・[公開短報 定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gale-finite-machines.pdf#page=2)

第4巡の問題07では、ちょうど7ランの二進語に相異なるアーベル平方が少なくとも ⌊n/4⌋+1 個あるという候補を得た。公開短報は6ラン以下で ⌊n/4⌋ 個を保証する。Solが数え方を原文と照合し、強い算術式を独立に再現した。全ラン長を一度に扱うLean証明には、構成した平方族の個数とこの式の接続が残る。問題06では、公表語を二か所で切ってつなぎ直す指定の約154.6億通りを検査し、いずれにも禁止平方が現れた。[07の独立査読](research-round-4/words/sol-review.md)・[05〜07の検証範囲](research-round-4/words/README.md)

## 問題03 Global Fibonacci Nim の成果

すべての $n\ge0$ と取り上限 $r$（初手上限なしを含む）について、$(2,2,n;r)$ と $(4,4,n;r)$ の勝敗は一山 $(n;r)$ と一致する。$(3,3,n;r)$ で勝敗が変わるのは、$n$ の Zeckendorf 表現の最小項が $2$ で、$r=1$ の場合だけ。このときサイズ3の山から石を1個取る手が勝ち手になる。

サイズ4で相殺が成り立つことを、通常の対称な応手が使えない境界ケースも含めて証明した。再現コードは $0\le n\le1200$ で分類を照合する。[サイズ2〜4の検算](problems/03-global-fibonacci-nim/verify_cancellation.py)

$(5,5,n)$ で先手が勝てる最小の取り上限は、$n>0$ のZeckendorf表現の最小項で決まり、例外が二つある。小さい順に最初の二項が $(2,5)$ なら上限1、最小項が3なら上限2で勝てる。例えば上限1では、$7=2+5$ の局面は必勝、$10=2+8$ の局面は必敗となる。$n=0$ は初手の上限をなくしても必敗。原稿には全 $n\ge0$ の証明を記し、計算では $0\le n\le1500$ の勝敗閾値を照合した。[サイズ5の証明](problems/03-global-fibonacci-nim/size-five-classification.tex)・[検算コード](problems/03-global-fibonacci-nim/verify_size_five.py)

## 当時の研究候補

初回探索以前の候補は 01 → 09 → 04。その後の経緯は[研究記録](NOTES.md)に記す。

- **01 Circular Nim (6,2)**。三山 $(24,1,c)$ の Grundy 値の最小加法周期96と開始点410を証明した。次は、この具体例や3巡の仕組みが既知かを先行研究の著者に照会する。[研究ノート](problems/01-circular-nim/notes.md) · [列挙結果](problems/01-circular-nim/results.md) · [再現コード](problems/01-circular-nim/verify_period96.py)
- **09 Sun の素数円順列**。$n\ge\max(6,4M)$ の構成を9通りの $M$、計733円で検算した。第3巡の別構成は $M>3$ のとき、この十分条件を下回る $n=2M+3$ にも届く。次は、ほかの $n<4M$ でも各辺から同じ素因数を除けるかを調べる。[構成コード](problems/09-sun-prime-circle/construct_circle.py)・[独立検算](problems/09-sun-prime-circle/verify_circle.py)・[第3巡の構成](research-round-3/games/09/proof.md)
