# パス付き三山Nimの最終周期と合法手のLean証明

固定する山 $a=0,\ldots,27$ の全28行で、残りの二山 $b,c$ の大きさを制限せずに、パスが残っている局面の必敗性と補完表の同値をLeanで証明した。各行の最小周期と、その周期が成り立つ最初の列も確定する。

| $a$ | 最初の列 | 最小周期 | 実際のゲームに関する定理 |
|---:|---:|---:|---|
| 9 | 20 | 10 | `least_game_row09` |
| 10 | 18 | 160 | `least_game_row10` |
| 27 | 4,849 | 1,920 | `least_game_row27` |

以下の定理名は `PassNim.FixedRows` 名前空間にある。`losing_iff_value27 a b c ha` は $a\le27$ の仮定の下で `PassNim.Losing true a b c ↔ value a b = c` を与える。`least_game_rows27 a ha` の対象はゲーム自体で、列 $b$ と $b+p$ に対して、任意の $c$ で $(a,b,c)$ の必敗性と $(a,b+p,c+p)$ の必敗性が一致することを平行移動と定義する。認定された開始位置から周期 $p_a$ が成り立ち、他の最終周期はすべて $p_a$ の倍数である。さらに正の周期を何に選んでも、その開始位置は表の数以上である。[ゲームの定義](../../../research-round-4/pass/PassGame.lean)・[各行の数値](generated.log)

## 合法手との同値

固定行の補完候補を $f(a,b)$ とする。第一の山を減らして $c=f(i,b)$、$i<a$ に行く手と、$a+b\ne0$ のとき通常Nimの $c=a\mathbin{\mathrm{xor}}b$ に移るパスを禁止値としてまとめる。$a=b=0$ のとき通常Nimが必敗なのは $c=0$ だけで、その終局にパスはない。通常NimとXORの同値には既存の `plain_losing_completion` を使う。[通常NimのLean証明](../PlainNim.lean)

各列で、$f(a,f(a,b))=b$ であること、$f(a,b)$ が禁止値でないこと、$c<f(a,b)$ かつ $b<f(a,c)$ なら $c$ が禁止値であることを調べる。これで、補完値の局面からどの山を減らしても必敗へ行けず、補完値でない局面には少なくとも一つの必敗手がある。第二の山を減らす手には対合性を使う。この論法を $a+b+c$ に関する帰納でパス付きゲームの定義に接続した。[帰納と判定条件](PeriodicRows.lean)

半径 $r=a+1$ を使い、各列 $b$ で $b-r\le f(a,b)\le b+r$ も検査する。$c<b-r$ なら $f(a,c)<b$ となるので、列の検査で実際に調べる $c$ は有限である。先行行の周期と $a$ より大きい2冪の最小公倍数を $P$ とし、全ての開始位置と32以上の $C$ を取る。$b\ge C$ で各行の値とXORは $b\mapsto b+P$ に対して値が $P$ 増える。$b\ge C+r$ なら対合の相手と必要な候補も $C$ 以上なので、一つ前の周期での列検査から次の周期の列検査を導ける。行ごとに $0\le b<C+r+P$ を `decide +kernel` で評価し、全28行の実測で45,285列を検査した。

## 最小性

開始後の周期語について、$0<d<p_a$ の全ての $d$ に対して、$f(a,x+d)\ne f(a,x)+d$ の実際の列 $x$ を記録し、各不等式をLeanで検査する。もしある $q$ が十分先で当てはまるなら、証人列を $p_a$ の倍数だけ先へ動かして $q$ を適用し、動かした分と $q$ の $p_a$ 倍部分を戻せる。従って $d=q\bmod p_a$ は必ず0となる。開始位置 $T_a$ の直前における $p_a$ の不一致からは、$p_a$ のどの正の倍数もそこから使えないことが従う。この結果と補完値・実際のゲームとの同値を合わせた。[任意の周期・開始位置についての証明](PeriodMinimality.lean)

## 合同条件と再生方法

数値の列の合同条件もゲームの定理として取り出せる。$y\ge5$ では $(10,32y,32y+5)$ が必敗であることと $y\equiv0\pmod5$ が同値。$z\ge5$ では $(9,16z+3,16z+8)$ と $(9,16z+5,16z+10)$ の両方が必敗であることと $z\equiv0\pmod5$ が同値。$y\ge50$ では $(27,128y+5,128y+18)$ が必敗であることと $y\equiv5\pmod{15}$ が同値である。[9・10行の合同条件](SmallRowQueries.lean)・[27行の合同条件](PassRowQueries.lean)・[二進入力への写像](../circuits/README.md)

Lean 4.37.0-rc1、Python 3およびC++17コンパイラが使える環境で、リポジトリの根から次を実行する。固定行の証明はLean標準ライブラリで再生できる。

```sh
python3 -B research-round-16/pass/fixed-rows/verify_lean_rows.py /tmp/zushi-pass-row-proof --jobs 3
```

生成器から得た28行の二進アーカイブのSHA-256は `37c302dc77ad703727d1581c22e1db0a884b644b7868b3bde513ab5c2388c8aa`。別実装による合法手検査を通した後に、Leanのカーネルが補完候補の数値と証明を検査する。生成器の正しさを仮定する公理は使わない。最終定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` の三つである。[再生スクリプト](verify_lean_rows.py)・[実行記録](lean-rows.log)・[独立した合法手検査](audit_pass_rows.cpp)

再生先を `LEAN_PATH` に追加すると、`import PassRows27` で完備な補完、`import PassRowPeriods10` と `import PassRowPeriods27` で最小性、`import PassRowQueries` で三つの合同条件を利用できる。
