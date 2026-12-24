# 問題01〜08：原典・後続文献の「脇の問い」棚卸し

## 使い方・記号

原文引用は各項目15語以内に切り出した。**量化**は引用の切れている部分を補ったもので、conjecture/proposal と theorem/remark を区別した。状況欄の PROVED / REFUTED は、その出典または本報告で与えられた証明・反例の状態であり、査読出版の有無とは別である。**NOT YET** は「照合した検索語・文献の範囲では解決を見つけていない」意味で、新規性・世界的未解決性の断定ではない。

分類: **(a)** 弱い量化・一様性・漸近などで既知方法に載せやすい、**(b)** 小反例が見込める、**(c)** 解決済みまたは既知結果から直ちに出る、**(d)** 本体と同等に難しい、または定式化不足。

現況の基準日はこの調査（2026-12-02）。主要な照合対象は指定原典、指定後続論文、2023 survey、2025 GONC6、2026年の関連arXiv preprints、OpenAlex/crossrefの引用一覧である。Semantic Scholar API は一部 429 で、その部分の引用網は未完了。未入手の文献は本文に推測を加えていない。

## 01 — Circular Nim CN(6,2) と simplicial Nim

| 問題/項目 | 原文引用 | 所在・量化 | 状況と根拠 | 分類 | 見込み・欠けている補題 |
|---|---|---|---|---|---|
| 01-K0 本体 | “unsolved game CN(6,2)” | KDH arXiv:2604.02587v1 §2 p.8；全6山局面 | **NOT YET**。KDHと後続 Necklace Games が未解決と確認。指定の二山断面の最終周期性は全分類ではない。 | (d) | K5以下を含む全zero-patternの一様なP証明。 |
| 01-K1 Open Problem 1 | “given by the linear combinations of the invariant vectors?” | 同 §8 p.28；一般SetNimで必要十分条件 | **NOT YET**。Prop.3.4は十分条件のみ。 | (d) | Prop.3.4と単一faceへ還元できない場合を繋ぐ判定補題。 |
| 01-K2 Open Problem 2 | “the invariant vector 1 the only invariant vector of a game?” | 同 p.29；唯一性を保証する条件 | **NOT YET**。Remark 3.3は個別障害のみ。 | (d) | 全binary P-vectorを除き、1の普遍性を示す構造補題。 |
| 01-K3 Conjecture 1 | “The only CircularNim games that admit invariant vectors” | 同 p.29；CN(3k,k+1),CN(3k+1,k+1),CN(3k+2,k+1),CN(n,n−1) | **NOT YET**。双方向と「1も不変」が未証明。k≤n/3の除外はRemark 3.3(6)で既知。 | (a)(b) | 列挙族での存在、及び非列挙族の排除。**CN(7,4)はこの族に入らないため反例ではない。** |
| 01-K4 Conjecture 2 | “every (non-trivial) sub-game of G” | 同 p.29；IRPで生じる全部分ゲーム | **NOT YET**。観察例による主張のみ。 | (b) | 各zero/merge還元でinvariant vectorを子へ継承する補題、または還元例の反証。 |
| 01-K5 Open Problem 3 | “Solve the game” | 同 p.29；SN(4,{{a,b},{b,c},{d}}) | **NOT YET**。Necklace Games §6 OP1が同じ前提を反復。 | (d) | 孤立dのSG値を含めたPN(3,2)の全Grundy制御。P集合だけでは直接足りない。 |
| 01-KR1 PathNim | “still-unsolved cases of PathNim” | Remark 3.3(1) p.9；k<n/2 | **PARTIAL**。KDH Thm4.1はk≥⌈n/2⌉を解く。 | (d) | 小kで反射対称を保つ分類。 |
| 01-D1 | “General results for LCN(n,k) for specific values of k” | Dufour–Heubach §6(1) pp.24–26 | **PARTIAL**。CN(7,3),(7,4),(8,3)は後続で解決、一般族は未解決。 | (d) | 非線形min構造を一様に扱う族ごとの補題。 |
| 01-D1a 自然な対角規則 | “diagonally across from each other are the same” | 同 §6(1)；CN(2m,m)候補 | **REFUTED**。同論文自身が反例を示す。 | (c) | なし。 |
| 01-D2 n=7 | “Results for n = 7” | 同 §6(2)；全k | **PARTIAL**。k=2,5を照合範囲で未解決、k=3,4は後続定理、k=1,6,7は古典的。 | (d) | 各未解決kの構成分類。 |
| 01-D3 subgames | “Can one make use of this fact” | 同 §6(3)；小Nim subgameの利用 | **PARTIAL**。KDHのIRPが構成的方法を与えるが全分類には至らない。 | (a) | 零/merge還元がoutcomeだけでなくSG値をどこまで保つか。 |
| 01-D4 variants | “there are numerous variations on this game.” | 同 §6(4)；5種の採取制限 | **未定式化の研究課題**。単一の命題ではない。 | (d) | 各式の量化と分類目標を固定する必要。 |
| 01-R2 CN(3,2) Grundy | “Find the Grundy values of all positions” | REGS Problem 2；全3山 | **PROVED**。CN(3,2)=Moore Nim(3,2)、Jenkyns–Mayberry公式（Suetsugu Thm5に再録）。 | (c) | 原Jenkyns–Mayberryは未入手、後続定理で確認。 |
| 01-E1 Conjecture 8.1 | “then n + 1 is also a zero position” | ES §8 p.28；全cycle complex,n | **REFUTED**。Horrocks Conjecture25 p.11、C(8,2)の明示手。 | (c) | なし。 |
| 01-E1a その逆 | “whether the converse holds for genuine zero positions” | ES §8 p.28；genuine position | **REFUTED**。Horrocks Q27 pp.11–12が同じcomplexで反証。 | (c) | なし。 |
| 01-E2a 倍加の前向き | “Is the position 2 · n also a zero position” | ES Q9.1 p.30；全Δ,n | **REFUTED**。Horrocks Q29 p.12の5頂点例。 | (c) | なし。 |
| 01-E2b 倍加の逆 | “Is the converse true?” | ES Q9.1 p.30、Horrocks Q29 p.12；全Δ,n | **REFUTED（本報告）**。6頂点graph complexで2·1はP、1はN。全729状態の独立帰納証明。Horrocksは未決と明記。 | (b) | **完了**。証明は`proof.md` §01。 |
| 01-E3 Q9.2 | “is then the position n · 1” | ES Q9.2 p.30；全スカラー倍 | **REFUTED**。Horrocks Q28、3·1の反例。 | (c) | なし。 |
| 01-E4 Q9.3 | “classify all complexes whose set of zero positions” | ES Q9.3 p.30；加算閉性 | **PROVED（構造特徴付け）**。Horrocks Thm12（circuits/P/Q同値）、Thm19（graph case）。有限一覧の意味では未拡張。 | (c) | 全complexのより明示的enumerative分類は別問題。 |
| 01-E5a Q9.4 前半 | “Does ∆ have a genuine zero position n” | ES Q9.4 p.31；min n=1へ正規化できるか | **NOT YET**。Horrocksと後続で解決を見つけず。 | (b) | genuine Pが存在するが全てmin≥2となるcomplex、または(min−1)だけ下げるP保存写像。 |
| 01-E5b Q9.4 後半 | “bounded by some function of v” | 同；頂点数vとmin max n | **量化が曖昧**。0もzero positionに含めるかで自明化する。 | (b) | 原文のnの範囲を確定してから攻める。 |
| 01-E6 Q9.5 | “does this property hold in general?” | ES Q9.5 p.31；全Nim-regular complexのNim-basis | **PARTIAL/NOT YET**。Reading Thm1.2はgraphのみ。一般はReading Q4.2と同値。 | (a)(b) | 高次元のexcluded-minor補題、またはD−FがDUOCとなる反例。 |
| 01-V1 一般族 | “does not settle the question regarding the set of P-positions” | DHV §3 p.17；CN(2ℓ+1,ℓ+1) | **NOT YET**。S1のみ一般化、ℓ=3のCN(7,4)は解決。 | (d) | S1以外の全成分の一様記述。 |
| 01-V2 残り成分 | “whether there are generalizations of the other components” | 同；S2,S3,S4の一般化 | **NOT YET**。S2の単純一般化はCN(9,5)で否定。 | (a)(b) | 代替成分構造、または不在証明。 |
| 01-SQ SG値 | “closed formula for Sprague-Grundy values of CN(4,2) is unknown” | Suetsugu arXiv:2501.12045v2 §5 p.14 | **NOT YET**。P判定とSG値は別。 | (a)(d) | 全隣接pair/singleton手を扱う完全なmex帰納。 |
| 01-N2 literal | “Solve any of the NecklaceNim NN(n, k, c) games” | Necklace Games §6 p.19；文どおり∃(n,k,c) | **PROVED（文どおり）**。c=2の同型と解決例。**派生c>2解釈はNOT YET**。 | (c)/(d) | 量化の修正が必要。 |
| 01-RQ4.2 | “Is it necessarily true that D−F is not a DUOC?” | Reading §4 p.8；Q9.5と同値のcover条件 | **NOT YET**。graphでは証明済み、一般complexは未解決。 | (a)(b) | Nim-regularな高次元反例、または証明。 |

**01の主要検索語:** `CN(6,2) Circular Nim periodicity`, `Circular Nim invariant vectors`, `SetNim invariant vector open problem`, `simplicial Nim converse P-position`, `Horrocks Question 29`, `simplicial Nim genuine zero position`, `Nim-basis disjoint unions of circuits`。照合した原典はKDH/DH/DHV/ES/Horrocks/Reading/Suetsugu/Necklace Games。Jenkyns–Mayberry原著、Dufour thesis、Penn thesisは**未入手**。

## 02 — Gale's Nim / Penultimate Nim

| 問題/項目 | 原文引用 | 所在・量化 | 状況と根拠 | 分類 | 見込み・欠けている補題 |
|---|---|---|---|---|---|
| 02-A8 本体 | “four heaps have distinct sizes greater than 2 is open” | GONC6 A8 p.63；3<a<b<c<d、3山消滅で終了 | **外部未査読公開証明あり**。aomussi commit 92c91b…のmatching完成分類を別途読解・有限検査。査読出版ではなく、全SG値でもない。 | (c)＊ | 正式な独立解説・査読が残る。今回の新規証明には数えない。 |
| 02-A8 一般化 | “play with h heaps and play finishes when k of them have vanished” | 同；一般(h,k) | **NOT YET**。(4,3)の方法は任意(h,k)を与えない。(4,2)はMeadows–Conoverのbase-4 claimだがfull proof未入手。 | (d) | 全境界P族と有界次数matching、有限状態周期性を同時に与える一般帰納。 |
| 02-Bardoe 2山SG | “The value of a two pile game a b is (a-1)^(b-1)+1” | Bardoe README “Two Pile games”；全正a,b | **PROVED（本報告）**。mexとXORの帰納。 | (c) | **完了**。証明は`proof.md` §02。 |
| 02-Bardoe nonzero | “There are no two pile games with value 0.” | 同；全正2山 | **PROVED**。公式からG≥1。直接、一山削除で終局可能。 | (c) | なし。 |
| 02-Bardoe 3山見出し | “Three pile games with value 0” | 同；見出しと例、全称命題なし | 表示例は全て説明可能。**派生**「P iff shifted XOR=0」も本報告で証明。 | (c)派生 | 派生命題として完了、原典に全称予想を託さない。 |
| 02-Bardoe 4山pairs | “a a b b” | 同 “Four Pile games…” | **PROVED for a,b≥2**。1を含む一般化は偽：(1,1,2,2)はN。 | (c) | なし。 |
| 02-Bardoe heap-1 | “Conj: 1 a b c where a^b^c=0” | 同；unshifted XOR=0の(1,a,b,c) | **PROVED**（公開分類・別読解）。heap1のXOR規則。 | (c) | なし。 |
| 02-Bardoe finite examples | “2 3 5 8” | 同、及び(2,3,9,12) | **PROVED finite**。f(2,3)(5)=f(2,3)(9)=3。単なる一般化の証拠ではない。 | (c)有限 | なし。 |
| 02-Legner | “until only n heaps are left” | Legner最終未解決節 p.15；非公式一般化 | **NOT YET**。詳細な量化はA8一般化に包含。 | (d) | 同上。 |
| 02-D1 派生断面周期性 | fixed pairでのeventual periodic gap | A8本体から明示派生 | **PROVED（外部公開証明）**。固定(a,b)のfが最終周期であることを有限状態で証明。数値更新ではない。 | (c)派生 | 全(h,k)への拡張は未解決。 |

**02の補足:** NowakowskiのBrouwer/Guy原文は**未入手**。Meadows–Conoverは(4,2)でA8の(4,3)と別parameter。検索語は `"Gale's Nim" "four heaps"`, `Penultimate Nim`, `"finite-state classification for four-heap Gale's Nim"`, `"Gale's Nim Conjectures"`, `"Gale's Nim" Grundy values`。

## 03 — Global Fibonacci Nim

| 問題/項目 | 原文引用 | 所在・量化 | 状況と根拠 | 分類 | 見込み・欠けている補題 |
|---|---|---|---|---|---|
| 03-main 全分類 | “variant played with multiple piles” | LRS arXiv:1509.08527v1；全山数・cap | 1山Thm9、2山Thm10/14はPROVED。3山以上の全分類は**NOT YET**。 | (d) | 本体。 |
| 03-D16 desired analogue | “It would be desirable to have a similar statement” | §7 p.9；Bouton型の存在・一意性・上界 | universal existenceはThm19の(3,4)で**REFUTED**（ただし独立証明は下記の穴あり）。一意性はThm17で証明済み。 | (d) | 実質的未解決部分はR18/Q21。 |
| 03-T17 uniqueness proof | complementary valueの一意性 | Thm17 p.9 |**PROVED（印刷ミス訂正込み）**。遷移capはb′−bではなく2(b′−b)。有限capでselected options⊂unrestricted optionsなので結論は保たれる。 | (c) | 証明の記述訂正のみ。 |
| 03-R18 明示open | “It remains an open question to determine a bound” | Remark18 p.9；補完値が存在する場合の上界 | **NOT YET**。Thm17は一意性のみ、任意汎関数の上界なし。 | (d)全般/(a)固定pair | **派生**：固定(a,b)で全c>B(a,b)がNである一様P応答族。 |
| 03-R18-H heuristic | “most of the time” | 同；密度・増大度の定義なし | **命題として未整備**。形式化すれば別命題。 | (a) | 「most」「not too much larger」を明示してから。 |
| 03-T19 no complement | “positions with no complementary values do exist” | Thm19 pp.9–12；全nで(3,4,n;∞)はN |**Source-asserted / 独立完全証明はNOT YET**。証明sketchに下記の誤り。法則自体のc≤1000との一致は定理証拠にしない。 | (c)修理 | 3つのP族と全option応答を一括帰納する完全証明。 |
| 03-T19-GAP | “z ∈ BB-3 ⊂ AB-2” | Thm19証明 p.11 | **REFUTED（本報告）**。z=2が反例、(0,1,2;6)はN。Thm19自体の反証ではない。修正**BB-4**はThm10で証明。 | (c) | その他reversible familyと全場合分けを再構成。 |
| 03-Q21 唯一の明示Question | “Are there any other two-pile Fibonacci nim positions” | Question21 p.12；(3,4)以外で全bがNか | **NOT YET**。有限探索は全称証明でない。 | (b) | 別pairと、全cで適法なP目的地を与える一様証書。 |
| 03-FN1 symbolic dynamics | “could be studied independently” | §6.2 footnote 1 p.7 | **研究提案、命題なし**。 | (d) | 具体的な形式化が必要。 |
| 03-follow-up | “Study Global Mem.” | Memgames §6 p.13 | **NOT YETの広い研究課題**。Q21/R18の解決ではない。 | (d) | Global Memの具体目標設定。 |

**03の既知結果からの即導:** paired heapsへのmirror戦略で、equal-pair分割可能な局面は任意capでP。従って補完値0はそのクラスで確定。一般のR18を解くものではない。journal本文は**未入手**で、引用はarXiv v1に限定。検索語は `"Global Fibonacci nim" "Question 21"`, `"complementary value" "Fibonacci nim" bound`, `"no complementary value" "Fibonacci nim"`。Memgames、Temperatures of Robin Hood、Karighattam、OpenAlex citing setを照合。

## 04 — Nim with a Pass / Subtraction Nim

| 問題/項目 | 原文引用 | 所在・量化 | 状況と根拠 | 分類 | 見込み・欠けている補題 |
|---|---|---|---|---|---|
| 04-main 3山 | “remains an important open question” | LMM §3 p.6、GONC6 A13、MFL §3.2 | **NOT YET**。2山やheap≤4の部分結果に留まる。 | (d) | Hirschの全2山Grundy値との同値問題を解く。 |
| 04-C1 reverse-mex iff | “has the reverse-mex property if and only if” | LMM Conj1 p.21；eventual period付きsubtraction sets | **NOT YET / 不備**。Definition 13のkの定義域が未指定でdist=0になりうる。 | (b)＊ | kを確定してcondition(a)を検証。 |
| 04-C2 additive set | “If s3 = s1 + s2” | LMM Conj2 p.21；全ordered triple | **NOT YET**、同じdist曖昧性。 | (a) | additive P-position式からdistの計算。 |
| 04-C3a | “where a,n∈N, we obtain (35)” | LMM Conj3(a) pp.21–22；S={a,2an,2an+a} | **NOT YET**。未証明の数値兆候を定理化しない。 | (b) | a=1,n=2,S={1,4,5}の完全g,h表、または一般帰納。 |
| 04-C3b | “for x ≥ a(2n + 3) + 1” | LMM Conj3(b)；S={a,(2n+1)a,(2n+3)a} | **REFUTED（本報告）**。a=n=1,x=6で真値1、(36)は0。全aのscaled反例もある。 | (b) | **完了**。ただし(35),(37),loop,3山本体は別。 |
| 04-C3(iii) | “For x ≥ a(2n+5)+1” | LMM Conj3 item(iii)；+5型 | **NOT YET**。 | (b) | S={1,5,9}などの全初期値証書。 |
| 04-MFL analytical | “whether this is even possible has remained an open question” | MFL §3.2 p.17；Bouton型解析解 | **NOT YET**。mainと同じ。 | (d) | mainと同じ。 |
| 04-MFL no-solution | “perhaps an analytical ‘solution’ … does not exist” | 同；非存在の可能性 | **非形式的**。「analytical solution」の言語が未定義。 | (d) | 式クラスの定義が必要。 |
| 04-MFL stability | “analytical tractability is a delicate, structurally unstable feature” | MFL §3.3 p.22 | **ヒューリスティック主張**。 | (d) | perturbation/stabilityの定量化。 |
| 04-MFL attractor | “outside … basin … have non-zero measure?” | MFL §5(1) pp.31–32；Nim/Chomp generic attractor | **NOT YET**。数値観測のみ。 | (d) | sheet空間と測度の定義。 |
| 04-MFL membership | “How can we quantify whether … belongs in the generic class?” | MFL §5(2) | **方法論課題**。 | (d) | generic classの判定尺度。 |
| 04-MFL finite-infinite | “infinite number of rule changes lead to different structural properties” | MFL §5(3)；有限/無限摂動の比較 | **未整備**。 | (a)/(d) | 収束位相と性質の定義。 |
| 04-MFL Lyapunov | “calculations of associated eigenvalues or Lyapunov exponents” | MFL §6.1 p.32,§7 p.37 | **NOT YET / 未定義**。 | (d) | 状態空間normと可微分構造。 |
| 04-Hirsch tasks | “quickly determine the Grundy value of an arbitrary position” | Hirsch arXiv:2010.10643 p.8；3つのアルゴリズム課題 | **NOT YET**。heap≤4等の例外あり。 | (d) | 「quickly」の複雑性モデルも必要。 |
| 04-Low rigidity | “characterize the finite subtraction sets that are pass-state rigid under expansion” | Low arXiv:2611.30147v2 §8 p.10 | **NOT YET**。2元集合等の部分結果のみ。 | (a)(d) | 全有限S,T拡張を扱う判定。 |

Askgaard arXiv:1902.06299v2には、全文で明示的なopen conjecture/questionを見つけられなかった。Thm1.6はadditive periodicityの**証明済み一般定理**で、3山passへそのまま適用できるという意味ではない。Chan–Low–Locke–Wong 2018は**未入手**、Hirschの要約と公開abstractのみ使用。

## 05 — Shuffle-square-free words

| 問題/項目 | 原文引用 | 所在・量化 | 状況と根拠 | 分類 | 見込み・欠けている補題 |
|---|---|---|---|---|---|
| 05-min alphabet | “minimum k such that there exist infinite shuffled-square-free words” | BJV §5 p.15；最小k | **NOT YET**。4≤k≤6。BJV Thm1で6、有限全列挙で3以下不可。2025/2026の後続要約も同じ。 | (d) | 本体4/5/6。 |
| 05-main 4 letters | “We conjecture that there exist infinite shuffled-square-free words over an alphabet of size 4” | BJV §5 p.15；全長square回避 | **NOT YET**。 | (d)全文/(a)閾値 | **派生D05はPROVED**。N=1へ戻すには短因子を全て制御。 |
| 05-D05 長因子派生 | 上記をsemi-length≥Nに弱める | **明示派生** | **PROVED（本報告）**。全k≥4であるN、Bukh–Zhou評価＋非対称LLL＋Kőnig。 | (a) | **完了**、ただし非構成的。 |
| 05-a2k exact | “finding a tractable expression of a2k for all k” | BJV §3 p.4；6文字のminimal squares | **NOT YET**。上界級数はある。 | (d) | exact minimal-square生成級数。 |
| 05-recognition | “recognizing words that do not contain any shuffled-square as a factor” | BJV §4 Thm2 p.9 | 含む言語Cは**NP-complete**、free言語Fは**coNP-complete（本報告で補正）**。印刷されたFのNP-completenessはNOT YETで、両立ならNP=coNP。 | (c) | BJV還元の向きを直せば完了。 |
| 05-poly generation | “there exists a polynomial-time algorithm that produces” | BJV §5(i) p.15；各Σ,n | **NOT YET**。k≥6でも元証明は非構成的。 | (a)固定k | 多項式に評価できるgood-prefix predicateと延長補題。 |
| 05-factor extension | “whether w is a factor of an infinite shuffle-square-free word” | BJV §5(ii)；入力Σ,w | **NOT YET**。εで存在問題を含む。k≤3だけ自明decision。 | (a)固定k≥6 | 有限長経験からarbitrarily longへのcomputable B(w)。 |
| 05-HRS OP4 | “Is ss({0,1}*) in P?” | HRS §2 p.5 | Binary recognitionはNP-complete（後続で解決）。P membershipはP=NPと同値で無条件に反証しない。 | (c) | なし（hardness問題として）。元Bulteau–Vialette原文は未入手、BJV/HHNTの記述を使用。 |
| 05-HRS OP5 closed form | “Determine a simple closed form” | HRS §2 p.5；a_k(n)全体 | **NOT YET**。HHNT (3.2)の包含排除はsimple joint closed formとは別。 | (d) | 全k,nの簡明式。 |
| 05-HRS SS asymptotic | “but we do not have a proof” | HRS §2 p.5；固定n,k→∞の2項 | **PROVED**。HHNT Thm1.1。 | (c) | さらに高次は05-13。 |
| 05-HRS RSS closed form | “we do not know a closed form for larger k” | HRS §4 pp.7–8；k>2 | **NOT YET**（全k,nの式）。 | (d) | 同上。 |
| 05-HRS RSS asymptotic | “but we do not have a proof” | HRS §4 p.8；固定nの2次予想 | **REFUTED＋修正PROVED**。HHNT Thm1.2が正しい第2項を導出。 | (c) | なし。 |
| 05-13 arbitrary terms | “methods can be extended to determine any finite number of terms” | HHNT §1 remark p.2；固定nの各有限階数 | **NOT YET**、初の未解決はk^{n−2}係数。 | (a) | 連結成分n−2のmatching tuple分類と交代和。 |
| 05-typical delta | “how big is δ(s) for typical words s?” | HHNT §1 p.2；一様random binary | **PROVED**。He–Post Thm1.2から奇数nはδ=1 whp、偶数nはδ≤2 whp、1への改善不可。 | (c) | 高次分布は別問題。 |
| 05-HHNT Conj1.5 | “then s is w.h.p. a shuffle square.” | §1 Conj1.5 p.2；even parity conditional | **PROVED**。He–Post Thm1.2を2^{2n−1}で割る。 | (c) | 最適error scaleは別に残る。 |
| 05-HP C5.2 | “lim |S_k(n)|^{1/n}=4k-2-o(1)” | He–Post §5 Conj5.2 p.20 | **NOT YET**。upper/lower非一致。 | (d) | 固定k→∞の根の評価。 |
| 05-HP P5.3 | “Is it true that |S_3(n)|=(9-o(1))^n?” | 同 Problem5.3 | **NOT YET**。 | (b) | 真に小さい指数上界、または同程度下界。 |
| 05-HP C5.5 | “c(01)=π²/6−1” | 同 Conj5.5 | **NOT YET**。数値一致は証明ではない。 | (d) | walk sumの厳密評価と極限。 |

**05の検索範囲:** BJV/HRS/HHNT/He–Post/Bukh–Zhou/GPP/GPR、OpenAlex citing lists、Pawlik 2026概説。Currie unpublished noteとMüller thesisは**未入手**。主な検索語は `shuffled-square-free 4 letters 2024 2025`, `shuffle squares sufficiently long avoid`, `eventually shuffle-square-free`, `shuffle-square-free polynomial-time`, `factor of an infinite shuffle-square-free`, `shuffle squares closed form`。

## 06 — Mäkelä・additive powers

| 問題/項目 | 原文引用 | 所在・量化 | 状況と根拠 | 分類 | 見込み・欠けている補題 |
|---|---|---|---|---|---|
| 06-M1 本体 | “Can you avoid abelian squares” | Keränen §8 Problem1、Rao Q3(1)、RR Q2；ternary period≥2 | **NOT YET**。FP Conj20も未証明。RR16 Thm10はperiod>5のみ。**長さ63の上限話と混同しない。** | (d) | 同一wordでperiod2,3,4,5も回避する構成。 |
| 06-M2 binary cube | “Can you avoid abelian cubes” | Keränen §8 Problem2、RR Q1；period≥2 | **REFUTED**。RR Prop1、計算補助のLyndon探索（今回再実行せず）。 | (c) | なし。 |
| 06-M3 binary long cube | “avoid abelian cubes of period at least p” | Rao Q4、RR Q3；∃p | **NOT YET**。問題08と同一。 | (d) | 1つの無限語と全長周期の証明。 |
| 06-M4 2-abelian square threshold | “2-abelian-squares of period at least p” | Rao Q2、RR Q5、RR16 Problem4 | **PROVED**。RR16 Thm11でperiod>60、p=61。計算証明は再実行せず。 | (c) | optimumは別に残る。 |
| 06-M5 minimum k | “What is the smallest k (if any)” | RR15 §4 Q4；binary長方形回避 | **PROVED k=2**。abelian(k=1)は不可避、Thm11でk=2が可能。 | (c) | 既知結果から3行。 |
| 06-M6 distinct 2-abelian squares | “How many distinct 2-abelian-squares” | RR15 §5 Q6；g(2)の正確値 | **NOT YET**。g(2)≥5、Thm11で有限性のみ。 | (d) | 上下値を一致させる。 |
| 06-M7 pure morphic cube | “Is there a pure morphic binary word” | Rao Q1、WORDS 1.6.13.7；全2-abelian cube | **NOT YET**。morphic constructionはpure morphic固定点ではない。 | (d) | 具体的endomorphism＋回避証明。 |
| 06-M8 ternary cutoff | “What is the minimal k” | WORDS 1.6.15.8；abelian squares period≥k | **NOT YET**。論理的には2≤k_min≤6。原文のstrict括弧を証拠にしない。 | (d) | k=5の派生改善でもperiod5排除と長期証明の両立が必要。 |
| 06-M9 binary cutoff | “period at least k over two letters” | WORDS 1.6.15.9；2-abelian squares | 存在はPROVED、**optimum NOT YET**。period>60はcutoff61という上界。 | (d)optimum | 下界と構成を一致。 |
| 06-S1 Carpi necessity | “effective characterization also” | Keränen §1 pp.2–3；4文字morphismの必要十分性 | **NOT YET**。2026後続もCarpi conjectureとして残す。 | (d) | size4でCarpi条件の必要性。 |
| 06-S2 simpler morphism | “Find a morphism simpler than Keränen’s” | WORDS 1.6.15.7 | **NOT YET/尺度未定義**。 | (d) | simplerの定量指標が必要。 |
| 06-S3 universal decidability | “Is is decidable for any morphism” | RR16 Problem2、WORDS 1.6.15.4 | **NOT YET**。spectral条件付き決定のみ。 | (d) | unit modulusとkernel退化の有限証書。 |
| 06-S4 CCSS coding | “Is there a morphism g” | WORDS 1.6.15.5；指定hとg(h∞(0)) | **文献上NOT YET、現存proofの量化確認が前提**。指定のfinite-coding no-go証明を一般morphism gと同一視しない。 | (a) | 明示g,pと回避証明、または同じクラスへのno-go。 |
| 06-S5 five-letter spectral | “morphism over 5 letters” | WORDS 1.6.15.10；固有値条件つきavoidance | **NOT YET**。 | (a) | 指定条件を全て満たすmorphismを1つ。 |
| 06-S6 three-letter spectral | “morphism on 3 letters” | WORDS 1.6.15.11；固有値条件つきabelian-cube-free | **NOT YET**。Dekkingの固有値3,2,1は厳しい条件を満たさない。 | (a) | 回避証明＋特性多項式。 |
| 06-S7 unit modulus | “eigenvalues of norm 1” | WORDS 1.6.15.12 | **NOT YET**。 | (d) | unit-modulusで有限ancestor/template族を与える補題。 |
| 06-A1 additive square | “infinite additive-square-free word’s existence” | Rao §1 p.1；有限整数alphabet | **PROVED（後続＋今回Lean再現）**。Shallit arXiv:2611.24441v1、6個の正整数。Mäkeläとは別問題。 | (c) | **証明・形式証明完了**。optimumは別。 |
| 06-A2 three-letter additive cubes | “We conjecture that for every alphabet” | Rao §3 p.11；gcd(i,j)=1,j≥6 | **PROVED（後続preprint）**。Jamet arXiv:2611.27519v1 Thm1はb≥4へ強化。有限graph証明未再実行。 | (c) | 出典証明をそのまま使用。 |
| 06-A3 specified alphabets | “Are there infinite additive-cube-free words” | Rao §3 Q5/RR16 Problem3；{0,1,2,3},{0,1,4},{0,2,5} | **PROVED（後続preprint）**。Jamet–Rosenfeld Thm4/Cor5。proof.cpp未入手/未再実行。 | (c) | 証明sourceの再現は未完了。 |
| 06-A4 remaining two alphabets | “The cases {0,1,2}, {0,1,3} … are left open” | Rao §3 prose remark | **NOT YET**。Jamet b≥4やQ5結果には含まれない。 | (b) | 各alphabetでの完全構成/不可能証明。 |
| 06-A5 optimum派生 | “either 4, 5, or 6” | Shallit §8；additive-square最小alphabet | **NOT YET**。下界4は3文字abelian square不可避から。 | (d) | 4/5文字構成または不可能証明。 |
| 06-KA1 binary cubes最小k | “smallest k for which k-abelian-cubes” | Rao §1；full（longではない） | **PROVED k=2**。Raoの構成＋abelian cube不可避。 | (c) | なし。 |
| 06-KA2 ternary squares最小k | “The same question … k-abelian-squares” | 同；full ternary | **PROVED k=3**。Raoの3-abelian構成、2-abelianは最長有限。 | (c) | なし。 |
| 06-E0 classical Erdős | “whether abelian squares can be avoided” | Keränen §1背景；finite alphabet | **PROVED**。4文字Keränen、3文字不可。 | (c) | なし。 |

**06の特に重要な文献差異:** Raoの「negatively to (1)」は実際にはbinary cube(2)へのcross-reference typoで、M1を反証しない。Keränen実manuscriptの§8は読んだが、Mäkelä Finnish thesisは**未入手**。検索語は `Mäkelä abelian squares half length 2 ternary`, `abelian squares period more than 5`, `pure morphic binary 2-abelian`, `additive-square-free finite alphabet integers 2026`, 各follow-up exact title。最近のJamet/Jamet–Rosenfeld/Shallitの有限graph証明のうち、今回再現したのはShallitのLean証明のみ。

## 07 — 二進語のアーベル平方数

| 問題/項目 | 原文引用 | 所在・量化 | 状況と根拠 | 分類 | 見込み・欠けている補題 |
|---|---|---|---|---|---|
| 07-main Conj1 | “at least ⌊n/4⌋ abelian squares” | Fazekas arXiv:2604.23188v1 Conj1 p.1；全binary长度n | **NOT YET**。境界/effective casesのみ。全8190語（n≤12）も確認するが証拠にしない。 | (d) | nontrivial squareから追加の相異なるsquareを強制する大域評価。 |
| 07-Conj4 equality | “then all the abelian squares are trivial.” | 同 Conj4後半 p.1；等号语言の全square | **REFUTED（本報告）**。ababの平方は{abab}のみで1=floor(4/4)、非自明。2014 ASM+|w|>4の別予想は対象外。 | (b) | **完了**。 |
| 07-Conj13 | “w contains at least ⌊i/2⌋+⌊j/2⌋” | 同 §5 Conj13 p.7；non-boundary | **印字どおりはwell-formedでない**：e(3)未定義、k変数再利用。修復coreも**NOT YET**。 | (a)small-part/(d)large-part | 変数・領域のerratum後、arbitrary runのdistinct square評価。 |
| 07-M(x,n) general | “difficult to work out in general” | 同 p.1,§6；全x,nの最小値 | **NOT YET**。 | (d) | distinct factorを保つ帰納の橋渡し。 |
| 07-Theorem6後半 | “The only words with one a” | 同 Thm6 p.2；1個aのminimizer分類 | **REFUTED（既知）**。bbbab等で分類漏れ。再計算で新規成果にしない。下界公式は別。 | (c) | なし。 |
| 07-Theorem8b | “The full set is as follows” | 同 Thm8(b) p.4；3個aのminimizer全分類 | **REFUTED（本報告）**。aaba（n=4）とababab（n=6）が欠落。n=4正解は全4語{aaab,aaba,abaa,baaa}。 | (b) | **完了**、Thm8(a)下界は反証していない。 |
| 07-2014 ASM Conj4 | “ASM word of length |w|>4” | Fici–Saarela Dagstuhl pp.34–35 | **NOT YET**。ababは長さ4で仮定外。 | (b)/(d) | 真に非自明squareを持つ長さ>4のASM、または分類証明。 |
| 07-FPS Conj5 | “A longest word containing only n inequivalent abelian squares” | Fici–Saarela Conj5 p.35、Simpson 0.4 | **NOT YET**。Parikh-equivalence classのほうで、distinct string版より強い。 | (d) | 上限4n+3とextremal形式。 |
| 07-circular | “minimum number … in a circular word” | Simpson Conj0.6 p.7 | **後続preprintで下界・補正分類PROVED**。元even-case listは(alternating word)で反例。線形問題とは別。 | (c) | 出典証明の再照合は本件の証明には不使用。 |
| 07-occurrences | “What is the minimum number of occurrences” | Simpson Q0.7 p.7 | **NOT YET（正確関数）**。後続でsuperadditivityとT(n)<n^{3/2}、τ=limT(n)/nの有限性がopen。 | (a) | τの有限性、または正確な閾値。 |
| 07-followup typographical | Table1 n=8のabbbabb | Fazekas Table1 p.3 | **長さ7の語で誤植**、abbbabbbが該当minimizer。Theorem7の反証ではない。 | (c)編集 | なし。 |

**07の全定理検査:** 新しい独立全因子実装でConj1/3/5/6/7/8(a)/10/11/12と修復Conj13の適用可能部分をn≤12で確認したが、これは有限検査であり定理証明ではない。Theorem6後半は指定の既知反例、Conj4・Thm8bは上記の明示反例を独立に確認した。Fici–Puzynina survey、Simpson 2018、Fici–Saarela Dagstuhl、Bhattacharjee preprintの関連節を照合。主要検索語は `"Binary Words Containing Few Abelian Squares" citations`, `"Abelian Square Minimal" conjecture binary word`, `"MDL(n)" "MNL(n)"`, `"Conjecture 13" abelian squares Fazekas`。

## 08 — 長いアーベル立方の回避

| 問題/項目 | 原文引用 | 所在・量化 | 状況と根拠 | 分類 | 見込み・欠けている補題 |
|---|---|---|---|---|---|
| 08-M period≥2 | “Can you avoid abelian-cubes of the form uvw” | RR Q1 §1/§3、N 1.6.13.8；binary | **REFUTED**。RR Prop1で不可。finite Lyndon computationは未再実行。 | (c) | なし。 |
| 08-Q3 本体しきい値 | “Is there a p ∈ N such that one can avoid abelian-cubes” | RR Q3 §3 p.5、Rao Q4；∃p,1つのword | **NOT YET**。finite長2500やp=3のdataは無限語定理でない。FP Problem21もopen。 | (d) | 全period≥pを一括証明、または全wordで任意大periodを強制。 |
| 08-N13.7 pure morphic | “Is there a pure morphic binary word avoiding 2-abelian cubes?” | N 1.6.13.7；binary fixed point | **NOT YET**。一般morphic構成はあるがpureでない。 | (d) | pure固定点＋証明。 |
| 08-N13.10 | “abelian cubes of period at least k can be avoided” | N 1.6.13.10 | **NOT YET**、Q3の反復。 | (d) | Q3と同じ。 |
| 08-N15.3 | “Can we avoid long abelian cubes over two letters?” | N 1.6.15.3；longをRRの意味に読む | **NOT YET**、Q3の非形式的反復。 | (d) | Q3と同じ。 |
| 08-N15.4 morphic decision | “How to decide whether a morphic word avoids (long) abelian power?” | N 1.6.15.4 | **全体はNOT YET**。RR-alg Thm2はtotal、no-unit-modulus、kernel横断条件つきでfixed pごとに可能。 | (a) | ∃pへのcomputable bound P(h,g,k)、unit modulus/kerの処理。 |
| 08-N15.5 CCSS coding | “such that g(h∞(0)) has no long abelian cubes?” | N 1.6.15.5；指定hと存在g | **NOT YET in searched literature**。CCSS有限符号no-goの既存主証明と一般morphismgを無断で同一視しない。 | (a) | 同じgのクラスでg,pと証明。 |
| 08-N15.6 heuristics | “Find good heuristics to compute candidates” | N 1.6.15.6 | **方法論課題**、真理命題ではない。 | (a)方法 | certified witnessなしの数値candidateは成果でない。 |
| 08-N15.12 unit modulus | “How to decide whether eigenvalues of norm 1 may be allowed” | N 1.6.15.12 | **NOT YET**。 | (a) | 有限なrealizable ancestor supersetまたは別証書。 |
| 08-FP21 finite distinct | “infinite binary word containing only a finite number of abelian cubes” | Fici–Puzynina Problem21 p.14 | **NOT YET**。**Q3と論理的同値を証明**：finite distinct⇒max period、bounded period⇒有限個のbounded factors。弱い別問題ではない。 | (c)同値/(d)本体 | Q3と同じ。 |
| 08-only000111 | “only 000 and 111 as abelian cube factors” | FP §5.1 p.14；元Mäkelä強版 | **REFUTED**。period≥2全てを無くすのでRR Prop1に反する。 | (c) | なし。 |
| 08-D1 ternary派生 | Q3の“two letters”を3文字へ | **明示派生** | **PROVED（既知）**。Dekkingのternary abelian-cube-free固定点、p=1。二元本体に情報を与えない。 | (c) | なし。prefix 155文字を検査したが証明は文献定理。 |
| 08-D2 2-abelian派生 | Q3の“abelian”を“2-abelian”へ | **明示派生** | **PROVED（既知）**。Rao 2015のbinary 2-abelian-cube-free、p=1。pure morphic問いは別。 | (c) | なし。 |
| 08-B 派生decision | fixed p判定を∃pへ弱める | N15.4/RR Thm2条件を維持 | **NOT YET**。pを列挙すればpositive半決定だが否定停止しない。 | (a) | existence時に有効なcomputable bound P。 |

**08の検索範囲:** RR 1507.02581v1、Néraud EATCS125、RR-alg、Fici–Puzynina survey、Rosenfeld thesis、Rao/HDR、CCSS、OpenAlexの18 citing records、2026 related papers。Mäkelä原著とDekking原著は**未入手**で、RR/Néraud/survey/HDRの再録を使用。検索語は `avoid long abelian cubes binary`, `abelian cubes only a finite number`, `morphic word avoids long abelian power eigenvalues`, `CCSS abelian cubes finite coding`, `pure morphic binary 2-abelian cube`。

## 全体の上位未解決候補と、特定された欠落補題

今回の証明・反例で閉じた項目を除く、停止時点の上位5候補。数値表の延長は次の方針に含めない。

1. **05-main、四文字のfull shuffle-square-free無限語。** D05の証明はsemi-length≥Nしか扱わない。欠けているのは、**有限個の短い悪事象（特にn=1,...,N−1）を長い因子の回避と同時に制御する構成または強いLLL/entropy-compression不等式**。単にNを小さくすると条件(3)が破れる。
2. **03-T19、(3,4,c) Zeckendorf法則の完全な帰納証明。** 残るのは**(3,3,n;2) (n∈B−2)、(2,4,n;2) (n∈AB−2)、(1,4,n;4) (n∈AB−1)がPであり、各合法手がこの候補P族か2山Pに応答できることの同時証明**。例(3,3,5;2)→(3,3,3;4)は同じ族へ戻れず、2山(3,3,0;6)への逃げが必要。BB-3はBB-4に修正する。
3. **01-E5a、genuine zero positionのmin=1正規化。** 欠けているのは**n↦n−(min n−1)1のP保存条件**、または「genuine Pがあるが全てmin≥2」の完全反例。有限box内でmin=1がないだけでは無限のP集合に証明にならない。
4. **08-B、条件付きmorphic decisionをfixed pから∃pへ。** RR-alg Thm2の仮定を満たす表示について、**あるpが存在すればP(h,g,k)より上でも回避できるような計算可能なP(h,g,k)**。pの逐次判定だけでは否定時に止まらない。
5. **06-D4、ternary abelian squares period≥5の派生改善。** 必要なのは**一つのwordでperiod5を避け、かつperiod≥6も全て避ける証明**。RR16 Thm2を使うにはprimitive h、no-unit-modulus、E_e(M_h)∩ker M_g={0}を満たす(h,g)と有限判定証書が必要で、具体的候補は未発見。

## 文献ステータスの注意

後続preprintで既に解決されていた項目（06-A1/A2/A3、05-HHNT Conj1.5、05-typical deltaなど）は、今回の新規成果としては数えない。一方で原典の問いと証明まで照合し、証明を補うlean/有限検査を実行した場合は、その確認内容を個別に記録した。原典の文が不十分な項目（04-C1、07-Conj13、01-E5b、06-S2）は、修復文を勝手に与えず、派生と明示してからでなければ攻略対象にしない。
