# 4,096平方のパス付き三山Nim証書をLeanにつなぐ

第10巡が計算で得た **1,833,381状態** の下界について、同じ代表と入力規約のまま、合法手の勝敗表と3階層の数え上げをLeanカーネルで検査した。対象は、固定順の三山を二進上位桁から同期して読み、余分な先頭零列を許し、パス未使用の必敗性を全ての非空入力で判定する有限DFAである。[第10巡の計算結果](../../../research-round-10-nov29/pass/handoff.md)・[2,048平方で形式検証した366,129状態](../short9/README.md)

圧縮証書から、10列接頭辞の短い応答を持つ**1,125,517代表**、3列応答で58,688親を細分した**673,441代表**、4列応答で12,120親を細分した**105,231代表**を読み直した。基礎代表と3列代表の番号を保つため、64ビットの区画は圧縮証書と同じ順に比較する。最後の4列代表は、親の内部で元の入力順に対応する4,096ビット応答の整数値を使って並べ直した。[列挙と検算](enumeration.log)

短い応答の厳密な昇順から基礎状態の単射を得る。3列を追加するときは、同じ基礎親に属する場合だけ旧代表との重複があり得るので、1,125,517＋673,441−58,688を得る。4列の段階では細分済みの基礎代表を除いてから親集合を作り、重複を各4列親につき高々1状態に抑える。基礎親と3列親が混同されないことは、細分済みの基礎親のビット集合を別途検査して示す。[基礎定理](Short10Bound.lean)・[3列の数え上げ](Three10Bound.lean)・[4列の数え上げ](Four10Bound.lean)

4列では、完成後に添字が4,096未満になる2山だけを表の引数に取る。その2山の接尾辞の組ごとに、必敗となる残りの山の値は高々一つなので、全応答を256回の表参照で計算できる。表参照のための山の入れ換えは合法手について証明した。応答は元の座標順でビット位置に戻すため、異なる表の向きを選んだ接頭辞でも同じ入力で区別できる。[合法手の対称性](LosingSymmetry.lean)・[4列の意味とビット位置](Four10Profile.lean)

3階層の一般定理と全定数モジュール、58,688親のビット集合をLeanで検査した。代表の検査では、勝敗表から各行の補完値だけを取り出し、行内で連続する値を一度に読み出せる。抽出した値関数が元の表と一致し、まとめて読んだ値が個々の値と一致することをLeanで証明した。4列では3方向それぞれの実際の証書から1代表を選んで先に検算した。[準備検査ログ](preparation.log)・[値関数の抽出と一致の証明](project_values.py)・[連続する値の読み出し](ChunkedProfile.lean)

基礎段階では1,125,517件を1,100個の証書に分け、全件を検査した。4,096平方の表の妥当性を仮定する `bound1125517FromWide` の依存公理は `propext`・`Classical.choice`・`Quot.sound`。この実行では `--packed-after 311296` で計算方法を切り替えた。[基礎段階の全検査ログ](base-kernel.log)

4列段階の105,231件も823個の証書で全件を検査し、段階の局所事実を元の表に結合した。基礎親のビット集合に対する全58,688件の検査も結合した。[4列段階の全検査ログ](four-kernel.log)

3列段階の673,441件は1,316個の証書で全件を検査した。この実行では `--packed-after 16384` を使った。後続の段階まで結合した `bound1740270FromWide` と `bound1833381FromWide` は、どちらも4,096平方の表の妥当性を仮定し、標準の三公理に依存する。[3列段階と全段階の結合ログ](three-kernel.log)

全4,096行を検査した `PassNim.wideComplete` を用いて、表の妥当性を定理の中で満たした。`PassNim.Large.bound1125517`、`bound1740270`、`bound1833381` の依存公理はそれぞれ `propext`・`Classical.choice`・`Quot.sound`。同じ表に11列接頭辞の証書を追加すると、形式検査済みの下界は2,216,447状態になる。[結合ログ](state-kernel.log)・[11列接頭辞の証書](../widearms/README.md)

## 再現

Lean 4.37.0-rc1と親ディレクトリに記したMathlibの版を使う。`FOUNDATION` は第4巡の基礎モジュール、`WIDE4096` は `verify_wide_table.py --side 4096` で生成・検査する4,096平方の表。2,048平方の `WideData.olean` と同じ作業ディレクトリを使わない。表の検査中も、各段階の `--prepare` で定数データを先にコンパイルできる。[基礎モジュールと勝敗表の手順](../README.md)

```sh
A=research-round-10-nov29/pass/witnesses_4096.bin.gz
P=research-round-16/pass/short10
python3 -B "$P/archive_base.py" "$A" "$BUILD10/base.tsv"
python3 -B "$P/archive_three.py" "$A" "$BUILD10/base.tsv" "$BUILD10/three.tsv"
python3 -B "$P/archive_four.py" "$A" "$BUILD10/base.tsv" "$BUILD10/three.tsv" "$BUILD10/four.tsv"

V="$BUILD10/projected"
python3 -B "$P/project_values.py" "$V" "$FOUNDATION" "$WIDE4096" --bridge

python3 -B "$P/verify_base10.py" "$BUILD10/base.tsv" "$BUILD10/base" "$FOUNDATION" --prepare
python3 -B "$P/verify_projected10.py" base "$BUILD10/base" "$FOUNDATION" "$V" "$WIDE4096" --packed-after 311296
python3 -B "$P/verify_projected10.py" base "$BUILD10/base" "$FOUNDATION" "$V" "$WIDE4096" --packed-after 311296 --finish-prefix 1125517

python3 -B "$P/verify_three10.py" "$BUILD10/three.tsv" "$BUILD10/three" "$FOUNDATION" "$BUILD10/base" --prepare
python3 -B "$P/verify_projected10.py" three "$BUILD10/three" "$FOUNDATION" "$V" "$WIDE4096" --base "$BUILD10/base" --packed-after 16384
python3 -B "$P/verify_projected10.py" three "$BUILD10/three" "$FOUNDATION" "$V" "$WIDE4096" --base "$BUILD10/base" --packed-after 16384 --finish-prefix 673441

python3 -B "$P/verify_four10.py" "$BUILD10/four.tsv" "$BUILD10/three.tsv" "$BUILD10/four" "$FOUNDATION" "$BUILD10/base" "$BUILD10/three" --prepare
python3 -B "$P/verify_projected10.py" four "$BUILD10/four" "$FOUNDATION" "$V" "$WIDE4096" --base "$BUILD10/base" --three "$BUILD10/three" --packed-after 0
python3 -B "$P/verify_projected10.py" four "$BUILD10/four" "$FOUNDATION" "$V" "$WIDE4096" --base "$BUILD10/base" --three "$BUILD10/three" --packed-after 0 --finish-prefix 105231
```

`--rows START STOP` で各証書の検査区間を指定できる。`--packed-after ROW` には分割の先頭位置を渡す。検査と結合には同じ値を使う。`--finish-prefix` は指定位置までの欠落のない区間を連結し、その段階の定理を検査する。勝敗表の検査中は `--witness-only` も加えると、表の妥当性を仮定した段階の定理だけを先に検査できる。補完値を取り出す手順を省く場合は、それぞれの検査器に `--prepare` の代わりに `--wide "$WIDE4096"` を渡すと、元の表を直接使って検査する。
