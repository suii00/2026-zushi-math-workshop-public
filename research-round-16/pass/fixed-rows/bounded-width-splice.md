# 幅を固定した複数行から短応答鍵ごとの状態を増やす

最小高位座標が2の接頭辞を使い、64行から76行までの固定行だけで既存の33鍵と交わらない335個の短応答鍵を得た。その代表数の合計は19,592,321。4,096平方の旧証書で既に得た寄与を超える鍵だけを置き換えると、最小高位座標0・1の証書との結合下界は **35,461,691状態** になる。[固定幅の応答頻度](high-two76.log)・[各鍵の代表数と旧寄与](high-two-keys76.log)・[最小高位座標0と1の証書](high-one-prefixes.md)

最小高位座標を $k$ とし、高位語 $(k,z,z+e)$ に低位幅 $W$ の接尾辞を加える。固定した行 $a$ が $kW\le a<(k+1)W$ にあれば、その行の低位応答を集合
$$
 \{(r,r'):0\le r,r'<W,\ F_a(Wz+r)=W(z+e)+r'\}
$$
として求められる。複数行の応答を合わせ、一つでも異なれば対応する高位語の状態は異なる。$k=2$ では $W=32$、$a=64,\ldots,76$ を使い、共同の開始位置1,574,883、周期460,800を用いて $z\ge128$ の全場合を有限区間に戻した。[区間内の応答を厳密比較する検査器](audit_high_one.cpp)

0〜2列の応答で使う固定行は、低位の幅 $w\in\{1,2,4\}$ について $kw\le a<(k+1)w$。$z$ が大きければ、短応答は剰余周期 $\operatorname{lcm}_{w,a}(p_a/\gcd(p_a,w))$ に従う。$k=2$ でこの周期は40。固定幅の各応答を色とすると、その色が現れる $z\bmod40$ の集合を記録できる。短応答鍵が出現する剰余集合と交わる色を数えれば、その鍵の内部で相互に区別できる状態数を得る。同じ鍵が別の山の順序や差 $e$ にも現れる場合は、最大個数を得た一つの族を使う。別々の短応答鍵の状態集合は互いに素である。[短応答鍵と色の照合](high_two_key_replay.py)

各短応答鍵を下位64ビット、上位9ビット、代表数、族の順で記録した。[機械で読める証書一覧](splice-keys.tsv)・[一覧生成](build_splice_keys.py)・[4,096平方証書との結合](splice_4096.py)

## 最小高位座標3と全749鍵の結合

$k=3$ では $W=16$、固定行 $a=48,\ldots,63$ を使う。固定幅の共同開始位置581,949、周期230,400。$z\ge256$ では短応答を剰余40で分類できる。差 $e=0,\ldots,4$ の各族を同じ方法で検査すると、382鍵が得られた。一つは以前の鍵と重なるので、代表数の多い方を採った。[幅16の応答頻度](high-three76.log)・[幅16の鍵と代表数](high-three-keys76.log)

結果として749鍵に合計41,049,149件の置換候補を得た。4,096平方の旧証書に対しては、増分がある738鍵だけを置き換える。その旧寄与45,741状態を除き、新たに41,035,587状態を加えると、下界は **43,206,293状態** になる。[4,096平方証書との結合ログ](splice-4096.log)

以下では $BUILD$ に検査済みの76行までのアーカイブ、旧証書の基礎鍵、および先行する33鍵の検査ログを用意する。[76行までの合法手検査](diagonal-74.md)・[先行する33鍵の検査](high-one-prefixes.md)

~~~sh
P=research-round-16/pass/fixed-rows
A=research-round-10-nov29/pass/witnesses_4096.bin.gz
c++ -O3 -std=c++17 "$P/audit_high_one.cpp" -o "$BUILD/audit-width"
"$BUILD/audit-width" "$BUILD/pass-rows76.bin" 76 32 40 128 3 > "$BUILD/width32.log"
"$BUILD/audit-width" "$BUILD/pass-rows76.bin" 63 16 40 256 4 > "$BUILD/width16.log"
python3 -B "$P/high_two_key_replay.py" "$BUILD/pass-rows76.bin" "$BUILD/width32.log" \
  "$A" "$BUILD/base.tsv" > "$BUILD/width32-keys.log"
python3 -B "$P/high_two_key_replay.py" "$BUILD/pass-rows76.bin" "$BUILD/width16.log" \
  "$A" "$BUILD/base.tsv" --high-minimum 3 > "$BUILD/width16-keys.log"
python3 -B "$P/build_splice_keys.py" --first "$BUILD/all-prefix-keys76.log" \
  --second "$BUILD/width32-keys.log" --third "$BUILD/width16-keys.log" --output "$BUILD/splice-keys.tsv"
python3 -B "$P/splice_4096.py" "$BUILD/splice-keys.tsv" "$A" "$BUILD/base.tsv"
~~~

749鍵の最終TSVのSHA-256は 14753661ea149214582d3f7fdabb50c7d8a35100c8bfb931e7380feaa9543f28。
