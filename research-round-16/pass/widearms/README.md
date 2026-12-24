# 問題04　4,096平方の表で2,216,447状態を区別

パス付き三山Nimの必敗性を固定順の二進上位桁から読み取る有限DFAには、従来と同じ入力規約で少なくとも **2,216,447状態** が必要になる。第10巡の1,833,381状態に、その証書で使うどの短応答鍵とも異なる383,066状態を加える。勝敗表は同じ4,096平方で、今回の追加分は計算証書による。[第10巡の証書と機械の規約](../../../research-round-10-nov29/pass/handoff.md)

第10巡の基礎接頭辞は三座標とも1,024未満だった。今回は11桁の接頭辞を使い、二座標を1,024未満、残る座標を1,024以上2,048未満とする。長さ0、1、2のどの共通接尾辞を連結しても、小さい二座標は4,096未満に収まる。合法手は山の入れ換えに対称であり、表がその二座標に対する一意な必敗補完を残る座標の大きさによらず与える。したがって三方向のどの接頭辞でも、元の入力順の73ビットを完全に決められる。[合法手の対称性](../short10/LosingSymmetry.lean)・[補完表の健全性](../../../research-round-4/pass/PassGame.lean)

各接尾辞長について、表の該当する小さな二座標を全て走査する。大きな第三座標を第1・第2・第3の各位置へ戻し、対応する元の接尾辞のビットを立てる。少なくとも一つの必敗応答を持つ2,565,342接頭辞の中に、第10巡の全1,125,517基礎鍵と交わらない383,066鍵があり、それぞれから代表を一つ選んだ。新しい基礎鍵は相互に異なる。第10巡の3列・4列代表もいずれかの旧基礎鍵を持つため、どの新しい代表とも区別できる。旧代表と新代表の接頭辞長が異なっていても、区別に用いる接尾辞は共通である。[列挙器](enumerate_arms.py)・[独立再計算](audit_arms.cpp)

## 再現

リポジトリ直下で実行する。`BUILD` は別に用意した作業ディレクトリを指す。C++17のコンパイラは符号なし128ビット整数をサポートしているものを使う。

```sh
A=research-round-10-nov29/pass/witnesses_4096.bin.gz
P=research-round-16/pass
python3 -B "$P/short10/archive_base.py" "$A" "$BUILD/base.tsv"
python3 -B "$P/widearms/enumerate_arms.py" "$BUILD/base.tsv" "$BUILD/arms.tsv"
c++ -O3 -std=c++17 "$P/widearms/audit_arms.cpp" -o "$BUILD/audit_arms"
"$BUILD/audit_arms" "$BUILD/base.tsv" "$BUILD/arms.tsv"
```

列挙器は整数ビット集合で補完表を作る。独立再計算は第10巡の真偽値配列による別実装で補完表を作り、別に求めた小範囲の合法手DPと照合する。その表に対し、全旧基礎鍵と全新代表の73通りの入力を一つずつ検査し、鍵の重複がないことを調べた。[再計算ログと生成証書のSHA-256](replay.log)

接頭辞長と表の向きが異なる場合も、同じ状態なら同じ短応答鍵を持つことをLeanで証明した。この補題の依存公理は `propext`・`Classical.choice`・`Quot.sound`。実際の証書から三方向の代表を一つずつ選び、対応する鍵を検査した。さらに先頭1,024件の鍵と旧基礎鍵との隙間を検査し、4,096平方の元の表に結合した。[応答の意味](WideArmProfile.lean)・[三方向の代表](WideArmSample.lean)・[Lean検査ログ](lean-sample.log)

形式検査では、新しい鍵が旧基礎鍵の昇順列でどの二鍵の間にあるかを各代表に添える。先頭と末尾では片側だけを検査する。範囲内の各鍵を表から再計算し、互いに異なることと旧代表すべてから区別できることを一般定理につなげる。圧縮した行から読み出す高速版は、元の座標順の全応答と一致する。[証書の条件](WideArmCheck.lean)・[数え上げ](WideArmBound.lean)・[圧縮した応答の一致](ChunkedWideArm.lean)

新しい383,066件を749個の証書に分け、全件をLeanカーネルで検査した。補完値関数と旧3階層を結合し、全4,096行の検査から得た表の妥当性 `PassNim.wideComplete` を代入した。これにより、正しく判定する有限DFAの状態数が2,216,447以上であることを `PassNim.Large.bound2216447` として証明した。依存公理は `propext`・`Classical.choice`・`Quot.sound`。[最終定理](State2216447.lean)・[全件検査ログ](kernel-replay.log)・[勝敗表との結合ログ](../short10/state-kernel.log)

下のコマンドは前節で作った `base.tsv` と `arms.tsv` を使う。`FOUNDATION`、`V`、`WIDE4096`、`BUILD10` は旧証書のLean再現と同じディレクトリを指す。全件の結合には、あらかじめ旧3階層の定理を用意する。[旧証書のLean再現](../short10/README.md)

```sh
python3 -B "$P/widearms/verify_arms.py" "$BUILD/base.tsv" "$BUILD/arms.tsv" "$BUILD/lean-arms" \
  "$FOUNDATION" "$V" "$WIDE4096" --base "$BUILD10/base" --three "$BUILD10/three" --four "$BUILD10/four"
python3 -B "$P/widearms/verify_arms.py" "$BUILD/base.tsv" "$BUILD/arms.tsv" "$BUILD/lean-arms" \
  "$FOUNDATION" "$V" "$WIDE4096" --base "$BUILD10/base" --three "$BUILD10/three" --four "$BUILD10/four" \
  --finish-prefix 383066
```

`--rows START STOP` で区間を検査できる。勝敗表の検査中は `--finish-prefix 383066` に `--witness-only` を加えると、表の妥当性を仮定した定理を先に検査できる。
