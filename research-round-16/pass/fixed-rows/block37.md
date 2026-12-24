# 行37までの無限勝敗表をゲームから検証する

パス付き三山Nimの最小山 $a=0,\ldots,37$ の全38行で、他の二山 $b,c$ の高さを一切制限せず、候補補完値 $f(a,b)$ が $c$ に一致することと局面の必敗性が同値であることを Lean カーネルで証明した。既存の自然数帰納による証明はそのまま使い、列の符号付きずれをバイアス64の8ビット整数として格納した。128列ごとのブロックにすることで、最長491,599個のずれの中から必要な値を取り出せる。[ゲームからの同値を与える補題](PeriodicRows.lean)・[圧縮表のシフト補題](BlockRows.lean)

各行の開始位置と、先行する全行および通常Nimの排他的論理和に共通する周期を使って有限検査区間を決めた。全38行の合計867,675列で、帯幅、対合性、パス・第一山の禁じ手、残りの必勝手の存在を検査した。512列までの証書1,718個に分割し、各ファイルのソースと生成したカーネルバイナリのハッシュを読み直した。行37では最初の261,199列の後に周期230,400を用いる。行37の合法手に対する最小周期性はこの証明の前提ではない。[生成と検査](verify_block_rows.py)・[全件の記録](block37-lean.log)

$y\ge456$ について、$(37,1024y+11,1024y+29)$ が必敗になることと $y\equiv6\pmod{225}$ が同値である。最初の225個をカーネルで検査し、$y$ に225を加えると両山に230,400を加えた形になることを使う。これを60ビットのブロックで入力を並べる補題と合わせ、任意長の入力で1の個数の225による可除性が一つの局面に還元できる。[行から入力への定理](../circuits/GameCounting225.lean)・[公理](../circuits/game225-lean.log)

リポジトリのルートから、[従来の固定行の環境](lean-rows.md)で検証した `PeriodicRows.olean` と `CountingProjection.olean` を用いる。次は専用の新しい作業ディレクトリに全ての生成物を作る手順である。

```sh
P="$PWD/research-round-16/pass"
D="$(mktemp -d)"
c++ -O3 -std=c++17 "$P/fixed-rows/pass_rows.cpp" -o "$D/make"
c++ -O3 -std=c++17 "$P/fixed-rows/audit_pass_rows.cpp" -o "$D/audit"
"$D/make" 37 800000 "$D/rows.bin"
"$D/audit" "$D/rows.bin" 37
python3 -B "$P/fixed-rows/verify_block_rows.py" "$D" --jobs 4
export LEAN_PATH="$D:$LEAN_PATH"
lean -o "$D/GameCounting225.olean" "$P/circuits/GameCounting225.lean"
for proof in GameCounting35 PackedCounting225 JointCounting225 OptimalCounting225 FiveInputCounting; do
    lean "$P/circuits/$proof.lean"
done
```

この順序で、行35の剰余判定、行37の8桁・60桁・1,800桁の配線、行0・1の小さい判定と行1の任意長の奇偶判定も同じ環境で再生できる。[1,800桁の公理](../circuits/optimal225-lean.log)・[行1の任意長の公理](../circuits/five-input-lean.log)

同じ入力と Lean 版なら `--stage data`、`--stage checks`、`--stage final` に分けてもよい。検査中の再開では証明済みモジュールのソースとバイナリのSHA-256を再照合する。
