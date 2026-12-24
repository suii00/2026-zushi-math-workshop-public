# 問題04　Sol独立査読

**結論。** 公開短報の下界14,172から、署名の追加集計なしに14,286を得る3行以内の導出は確認できなかった。一方、成果リポジトリの既存計算を認めれば、14,286以上は既に3行で従う。14,286という数自体も第3巡で既出。第4巡の成果は、公開値より強い下界を**ゲーム規則からのLean証明として認証すること**であり、新しい数値記録ではない。

## 3行テスト

1. 第1巡は短報と同じ8桁接頭辞・2桁接尾辞を使い、範囲を $0\le A,B<128$ に広げ、空を含め26,218個の相異なるマスクを計算した。[第1巡コード](../../research-round-1/04-09-11-12/pass_masks.py)
2. 相異なるマスクを持つ二つの接頭辞は、同じ後続2桁で勝敗が分かれるため、同じ状態に到達できない。[公開短報・定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)
3. よって状態数は少なくとも $26{,}218>14{,}286$。第2巡の107,644からも同じ比較で従う。[第2巡報告](../../research-round-2/games-sequences/report.md)

この導出の26,218と107,644は**既存の計算結果**であり、公開短報に記載された数値でも、このLeanビルドが認証する数値でもない。第3巡は今回と同じ73語・辺長83で14,286を独立二実装で計算済みだった。第4巡の137,116も追加の計算候補であり、14,286のLean定理から従うものではない。[第3巡報告](../../research-round-3/games/report.md)・[第4巡の追加計算](README.md)

## 公開済みの結果から試した経路

- **短報・定理2と付録A。** 8桁の接頭辞、2桁の共通接尾辞、$0\le A\le B<128$ と $C<256$ の範囲で、34,038個の非空接頭辞から14,172種類を数えている。$A\le B$ は接頭辞の選択範囲で、判定器の入力に三山の整列を要求していない。原典は正の任意共通幅、MSB-first、余分な先頭ゼロ可で、パス未使用・終局パス禁止の三山を対象とする。受理するDFAの存在は主張しない。オンライン原典はこのセッションの検索ツールとシェルでは取得できず、既存ローカルPDFの全3頁を読むことで照合した。PDFのSHA-256は `e9c3fe65bfe40cfc834e3642d834f721a2ebfad7aa6ec71e7a488640ca5dafb9`。[公開短報](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf)
- **空マスクの +1。** 接頭辞 $(0,0,2)$ に2桁をつなぐと $a,b\le3$ かつ $c\ge8$。短報の $F(a,b)\le a+b+1\le7$ で全64ビットが0。したがって公開値と合わせて14,173。0・1桁を追加した場合も同じ不等式でそれぞれ $2>1$、$4>3$ だから、この同じ接頭辞が今回の全零署名を実現する。
- **座標交換。** 旧非空マスク集合を $S$、低位桁で最初の二山を交換するビット置換を $\tau$ とする。対称性が保証するのは $S\cup\tau S$ が実現可能であることまで。$S$ が既に交換で閉じる可能性を対称性だけでは排除できず、$S_3$ の他の置換にも同じ問題がある。$|S\cup\tau S\cup\{0\}|=28{,}345-|S\cap\tau S|$ なので14,286には交差が14,059以下と示す必要がある。原典記載の14,172だけからその保証は得られない。ただし付録コードの出力集合を実際に交換して数えれば交差は2,127で、空を含め26,218となる。これは**追加の有限集計**であり、第1巡で既に同じ数値が得られていた。7桁に切る経路では、辺長83で2桁接尾辞だけなら11,085種類にとどまる。[独立集計ログ](sol-check.log)
  付録Aの再現コードに追記するなら次の3行で確認できる。「公開コードで再計算してよい」場合の短い導出であって、掲載済みの定理の数値だけからの導出ではない。

  ```python
  S = set(masks.values())
  T = {sum(((m >> (16*i+4*j+k)) & 1) << (16*j+4*i+k) for i in range(4) for j in range(4) for k in range(4)) for m in S}
  assert len(S | T | {0}) == 26218 >= 14286
  ```

- **構造定理と後続文献。** 短報定理1の同一単射による可換群表示の排除には、DFAの状態をそのような群表示へ変換する議論がない。Hirschの一意補完・二変数再帰は計算を正当化するが、署名の個数は別途数える必要がある。Askgaardの加法周期性は固定行の性質であり、広い三座標範囲にわたる別々の残余数の評価になっていない。Low–Chanの小さい山の分類やChanらの最大4の分類も、今回必要な規模の署名族を与えない。[Hirsch](https://arxiv.org/abs/2010.10643)・[Askgaard](https://arxiv.org/abs/1902.06299v2)・[Low–Chan](https://math.colgate.edu/~integers/pg2/pg2.pdf)・[Chan–Low–Locke–Wong](https://www.sciencedirect.com/science/article/pii/S0166218X18301161)
- **近年の異種ルール・分解。** Miyadera–Manabe–Singh (2025) の定義19は同じパス規則だが、系2のXOR公式はしきい値が偶数の場合で、原ゲームのしきい値は1。Larsson–Manabe–Miyadera (2026) は別の減算ゲームを解き、原ゲームの一般公式は未解決と述べる。Carret (2026) の split sum では一回パスを $G\circ *$ と表せる（Remark 1）が、そこからこの入力言語の残余数を評価する結果は見つからなかった。Lowの10月論文は二元減算集合の分類、短報より後の11月23日稿も減算集合の互換拡張と剛性が主題で、いずれも固定順三山の二進DFAに対する下界を与えない。これらはDFA非存在や「これ以上の下界は未発表」といった包括的主張の根拠にはしない。[2025論文](https://math.colgate.edu/~integers/zg3/zg3.pdf)・[Larssonほか](https://arxiv.org/abs/2605.14321v1)・[Carret](https://arxiv.org/html/2608.14230v1)・[Low・10月](https://arxiv.org/abs/2610.25829)・[Low・11月](https://arxiv.org/abs/2611.30147)

## 独立再計算

組を整列させず、補完表・mex・XOR公式を使わずに、合法手から必敗を直接計算した。パス使用済み→未使用の順に、三重ループの辞書式順序で局面を訪ねる。各山の方向につき、残り二座標を固定した直線上で既に必敗が現れたかを保持する。直線上で先に訪れた局面はちょうどその山を減らす合法手。これら三つのフラグも、合法なパス先の必敗ビットも立っていないときだけ必敗と記録する。これは局面ボックスの外の値を参照せず、ゲームの帰納そのものになる。短報の長方体と今回の最大山331の立方体を別々に計算した。

辺長82で13,953、83で14,286。署名を73ビットの整数にし、各署名の辞書式最小接頭辞と組んで昇順に直列化した185,718バイトは、Lean生成器の全14,286レコードと**バイト単位で一致**した。[C++検算](sol_check.cpp)・[ログ](sol-check.log)

```sh
cd research-round-4/pass
clang++ -O3 -Wall -Wextra -std=c++17 sol_check.cpp -o /tmp/sol-pass-check
/tmp/sol-pass-check /tmp/sol-pass-reps.bin
shasum -a 256 /tmp/sol-pass-reps.bin
python3 -B - <<'PY'
from pathlib import Path
from make_certificate import pass_table
from make_witnesses import representatives
items = representatives(pass_table(332))
want = b''.join(code.to_bytes(3,'little') + mask.to_bytes(10,'little') for mask, code in items)
assert Path('/tmp/sol-pass-reps.bin').read_bytes() == want
print(f'Exact byte-for-byte match to Lean generator: {len(items)} records, {len(want)} bytes')
PY
```

## Lean仕様・公理監査

- `Losing` は三つの通常手をすべて列挙し、パスは `true` から `false` への一方向、かつ非終局に限定。整礎測度 `2*(a+b+c)+p.toNat` は両種類の手で減る。局所チェックは対称性、行ビット集合の初期値・更新、候補高さの除外とすべての小さい高さの被覆を確認。最初の二山が332未満という仮定の下で第三山の高さは任意。原点例外はパスなしの原点補完0の証明を通る。[ゲーム定義と健全性](PassGame.lean)・[行検査](PassCertificate.lean)
- `Correct` は空語を除く全語を量化し、桁の三つ組を固定順でMSB-firstに復号して `Losing true` と受理を同値とする。先頭ゼロを押し込んでも定義上同じ数になる。区別に使う空の**接尾辞**は長さ7の接頭辞と連結するので、空の**全入力**を仮定しない。入力を整列済みに限定する版、LSB-first、外部の長さ情報を与えるモデルにはこのまま適用できない。[入力・連結補題](PassWords.lean)
- 証書は生成器を信頼するのではなく、具体的ブロックの `decide +kernel` と、全区間の結合を通る。署名が厳密昇順なので異なる代表番号から同一状態に達せず、`Fin 14286` から状態への単射を得る。`Machine` の受理述語は `Prop` で、決定可能性を追加仮定していないため通常のDFAを含む。最終定理は正しいDFAを仮定する条件付き下界であり、存在・最小値の確定や非正則性は示さない。[証人検査](PassRanking.lean)・[最終定理](PassBound.lean)
- Lean 4.35.0・Mathlib v4.35.0で、既存の生成済みモジュールを読み込ませた最終ファイルを独立に再実行した。 `#check` の型は `(m : Machine) [Fintype m.State] (h : Correct m) : 14286 ≤ Fintype.card m.State`、`#print axioms` は `[propext, Classical.choice, Quot.sound]` のみ。 `sorryAx` やネイティブ計算を信頼する公理は依存に含まれない。
- さらに [verify.py](verify.py) で一時ディレクトリから全生成・全再ビルドを実行し、ゲーム表83個・証人112個を経て最終定理まで終了コード0。独立再ビルドの標準出力と[保存済み全ログ](kernel-build.log)を `cmp` で照合した。
