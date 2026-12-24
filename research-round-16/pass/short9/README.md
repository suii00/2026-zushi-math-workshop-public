# パス付き三山Nimの9列接頭辞から得る366,129状態の下界

固定順の三山を二進上位桁から同期して読み、余分な先頭零列を許し、パス未使用の必敗性を判定する有限DFAを考える。各山を0〜511とした9列の接頭辞へ、長さ0、1、2の73通りの共通接尾辞をつないだ。応答が非零の接頭辞は1,167,834個で、異なる応答列は全零を含めて **366,129種類**。同じ状態に達した接頭辞は同じ接尾辞に同じ応答を返すので、相異なる応答列の数が状態数の下界になる。[入力言語と公開定理2](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/nim-pass-obstructions.pdf#page=2)

既存の2,048平方の勝敗表を使い、Leanで形式検証した下界を149,423から **366,129** に更新した。全716区間の証書を検査し、最終定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` だった。4,096平方の計算で得た既存の **1,833,381** のうち、0〜2列だけで得た1,125,517種類の基礎署名に、今回の366,129種類が全て含まれることも照合した。[最終定理](State366129.lean)・[全区間の検証ログ](kernel.log)・[4,096表の計算と独立検証](../../../research-round-10-nov29/pass/README.md)

各接尾辞の長さを $d\in\{0,1,2\}$ とする。接尾辞で補完した第1・第2山の高さは $2^d\cdot511+(2^d-1)\le2047$ である。第1・第2山の下位ビットの組ごとに、勝敗表は必敗となる第3山の高さを高々一つ返す。したがって73個の応答ビットは1+4+16回の表参照で計算できる。証書では接頭辞の27ビットと署名の73ビットを1レコードに格納し、署名順に並べる。Leanは各レコードを勝敗表で再計算し、境界を含め次の署名より厳密に小さいことを確認する。[レコード検査](Short9Check.lean)・[入力との対応と単射](Short9Bound.lean)

独立照合では、三山の最大・中間・最小値の順に進む別の合法手再帰で全ての署名を作り直し、366,129代表と種類の全体が一致した。さらに以前の圧縮証書から10列の基礎代表を読み取り、4,096表で全1,125,517署名を再計算して包含を確認した。[独立照合](audit_short9.py)・[列挙と出力](enumeration.log)

## 再現

リポジトリ直下から実行する。`BASE_BUILD` は第4巡のLeanモジュール、`WIDE_BUILD` は第16巡の2,048平方勝敗表とその証明、`SHORT_BUILD` はこの証書の作業ディレクトリとする。Lean 4.37.0-rc1と親ディレクトリに記したMathlibの版で検査した。[勝敗表のビルド手順](../README.md)

```sh
SHORT9=research-round-16/pass/short9
python3 -B "$SHORT9/enumerate.py" "$SHORT_BUILD/records.tsv"
python3 -B "$SHORT9/audit_short9.py" "$SHORT_BUILD/records.tsv" \
  --archive research-round-10-nov29/pass/witnesses_4096.bin.gz
python3 -B "$SHORT9/verify_short9.py" "$SHORT_BUILD/records.tsv" "$SHORT_BUILD/run" \
  "$BASE_BUILD" "$WIDE_BUILD" --jobs 4
python3 -B "$SHORT9/verify_short9.py" "$SHORT_BUILD/records.tsv" "$SHORT_BUILD/run" \
  "$BASE_BUILD" "$WIDE_BUILD" --finish-prefix 366129
```

中断した検査は、同じ作業ディレクトリと同じ入力を渡すと、入力とビルド成果物のハッシュを照合して終了済みの区間を再利用する。`--rows START STOP` で半開区間に重なる区間だけを検査できる。
