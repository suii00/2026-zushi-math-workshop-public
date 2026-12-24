# 第17巡の Lean 検証

[研究草稿と計算記録](../../research-round-17/README.md)に対応する Lean 4.36.0 の独立パッケージ。外部ライブラリは不要。以下の定理名は共通の名前空間 `Workshop17` を省略している。

| 問題 | ゲーム・語・数から検証した範囲 | 今回の範囲外 |
|---|---|---|
| 03 | 全28行の勝敗、等山6の最小性と非有界な変化、全取り限定点、補遺 A–C、D の桁数え上げ | 正則性、密度、補遺 D の一般の $N$ に対する漸近計算 |
| 13 | 一回細分の合法手、定理3、系4、初期穴を固定した二つの同値 | 半分下界の一般証明、計算量の帰着、完全二部グラフの補論 |
| 07 | 山をまたぐ相異なる Abelian 平方の構成、両山の同時加算 | 単峰性から場合分け・基礎評価を導く部分。単峰語定理の全体は未完 |
| 09 | 合同式の有限展開、置換不変性、重みの算術、余りの類列の構成と限定した最適性 | 解析的大篩、重みの総和と平方因子の除去、整数を割り当てた円の完成 |

## 再現と監査

リポジトリ直下から次の順に実行する。最も重い処理は問題03の有限表の検証である。

```sh
cd lean/round17
lake build
lake env lean Audit.lean
lake env leanchecker --verbose Workshop17
```

GitHub Actions の Linux 環境では、大きな証明項の検査時にスタックを広く取るため、最後のコマンドを次のように実行する。Lean 4.36.0 に同梱された同じ検査器を使い、全モジュールを対象とする。

```sh
(
  ulimit -s 65536
  LEAN_NUM_THREADS=2 lake env lean -s65536 --run "$(lean --print-prefix)/src/lean/LeanChecker.lean" --verbose Workshop17
)
```

[Audit.lean](Audit.lean) で主要52定理の依存公理を表示する。[記録](audit.log)の公理は `propext`、`Classical.choice`、`Quot.sound` の部分集合。独自公理や未証明項は使っていない。最後のコマンドはビルド済みの各モジュールの宣言を、インポート後の環境に対して Lean カーネルで再検査する。同じカーネルを使うので、別実装による独立検証とは区別する。

## 03　Global Fibonacci Nim

[本文・補遺 A–D](../../output/pdf/fibonacci.pdf) のうち、補遺は10ページから。次の上限は通常 $2d$、一部の定理では $kd$ とする。初手の上限を設けず、全取りを含めて勝ち手を数える。

### 証明の流れ

1. [Fibonacci.lean](Workshop17/Fibonacci.lean) で `Lose k a b n r` を総石数が減る再帰で定義。`Win k a b n d` はどれか一山から $d$ 個取って勝てること、`Sole` は勝てる取り数が一意であることを表す。同じ取り数で複数の山から勝てる場合は1種類と数える。`ThirdWin` は第三山に限定する。
2. [Zeckendorf.lean](Workshop17/Zeckendorf.lean) と [ZeckendorfTiles.lean](Workshop17/ZeckendorfTiles.lean) で非連続項和、最小添字、繰上り、全自然数のタイルへの一意な所属を証明した。`stability_iff` は補題2を強化する。$k\ge5$ では、ずれの最大差が $D$ 以下のすべての配置で親への手が最小になるための必要十分条件が $3D\le F_{k-3}$。$k=14$ の限界は29で、草稿で必要なのは17。定数の必要性は一つの点だけを動かす反例から従う。
3. [Data.lean](Workshop17/Data.lean) は閾値表を1欄9ビットで格納する。0は可変の標点。初期表での0は補完値に対応する。[generate_data.py](generate_data.py) は元の表からデータを再生成できるが、Lean のビルドは Python を実行しない。検証の根拠は表を作ったプログラムの正しさに依存しない。
4. [ZeckendorfLocal.lean](Workshop17/ZeckendorfLocal.lean) の `Certificate` が要求する位置、境界、合法手を [Reflection.lean](Workshop17/Reflection.lean) で真偽値に写し、[Certificate.lean](Workshop17/Certificate.lean) の `verified` が `decide +kernel` で満たす。固定二山の順序を保ち、49行それぞれで P、PS、SO、OS、OE、ES を検査する。初期18,081欄と隣接71,197欄で計89,278欄。
5. [ZeckendorfBridge.lean](Workshop17/ZeckendorfBridge.lean) は有限条件から無限再帰を復元する。[ZeckendorfSix.lean](Workshop17/ZeckendorfSix.lean) の `classify` は具体的な証明済みの表を用い、$a,b\le6$ の全 $n,r$ に通用する。`six_fib`、`sole_iff_six` が等山6の二つの無限族と全取り限定点を与える。[Zeckendorf34.lean](Workshop17/Zeckendorf34.lean) は $(3,4)$ の三値公式と補完値の不存在を証明した。
6. [OneHeap.lean](Workshop17/OneHeap.lean)、[Comparison.lean](Workshop17/Comparison.lean)、[Consequences.lean](Workshop17/Consequences.lean) を合わせると、`opposite` は任意の倍率を最終的に両方向で超える。`smaller` は $a<6,n>0$ なら $\tau_a(n)\le z(n)\le\tau_a(n)+1$ を与える。従って最小サイズは6。[Examples.lean](Workshop17/Examples.lean) は表と独立に369と377の証明を合法手から生成し、カーネルで検査する。

### 形式化から得た結果

- [Spectrum.lean](Workshop17/Spectrum.lean) の `separation` は勝てる取り数 $d<e$ が同じ山にあるとき $(k+1)d<e$ を示す。小さい手の直後に差だけ取れると、大きい手と同じ移動先をより厳しい上限で相手に渡せてしまう。`sharp_six` は $e=3d+1$ が任意に大きな $d$ で実現することを示す。
- [ZeckendorfCompact.lean](Workshop17/ZeckendorfCompact.lean) と [Transfer.lean](Workshop17/Transfer.lean) の `transfer` により、$n\ge359,d\ge11$ で等山6における勝ち手は、全取りと、一山 $n+8$ の勝ち手で $3d<n$ を満たすものに限り、逆も成立する。$n=358,d=44$ および偶数 $j\ge16$ に対する $n=F_j+23,d=10$ で両限界が鋭い。
- [ManyWins.lean](Workshop17/ManyWins.lean) の `prescribed`、[Consequences.lean](Workshop17/Consequences.lean) の `exactly_m` は $s_i=\sum_{h<i}F_{14+3h}$ と置いたとき、$n=s_m-8$ の勝ち手が $s_1,\ldots,s_{m-1},n$ のちょうど $m$ 種類であることを示す。例えば $(6,6,8731)$ では377、1974、8731だけが勝てる。[直接再帰の照合](../../research-round-17/03-global-fibonacci/spectrum.log)も参照。
- [AllRows.lean](Workshop17/AllRows.lean) は全行の大きな勝ち手を標点で記述する。[DigitCount.lean](Workshop17/DigitCount.lean) の `weighted_count` は $0<x<F_k$ の最小添字 $j$ に付けた任意の自然数重み $w(j)$ の総和が $\sum_{2\le j<k}F_{k-j}w(j)$ に等しいことを証明する。補遺 D はこの数え上げを一般の区間に延ばした通常の数学的証明である。

## 13　Fool’s Solitaire

[Solitaire.lean](Workshop17/Solitaire.lean) と[原稿](../../research-round-17/13-solitaire/subdivision.md)。有限単純連結グラフの各辺に頂点を1個挿入する。最小次数3以上で辺数を $m$ とすると、終局の駒数は高々 $m-1$ で、達成可能なことと元グラフのハミルトン路の存在が同値になる。`theorem3` は初期穴が自由な場合である。穴を指定するとさらに次の必要十分条件を得る。

| 初期穴 | $m-1$ 個を残す条件 |
|---|---|
| 元の頂点 $z$ | 向きを選ぶと2番目が $z$ になるハミルトン路がある（`old_hole_iff`） |
| 辺 $e$ の細分点 | $e$ の一端から出発し、最初に $e$ 以外の辺を通るハミルトン路がある（`edge_hole_iff`） |

初期穴を辺 $e$ の細分点とし、最終配置をその点以外の全細分点だけに駒がある状態に指定する場合は、頂点数3以上のもとで $e$ を通るハミルトン閉路と同値になる（`corollary4`）。この最後の同値は最小次数3を必要としない。

## 07　二進語の Abelian 平方

[Abelian.lean](Workshop17/Abelian.lean) と[原稿](../../research-round-17/07-abelian/unimodal.md)。`theta` は語を文字列として重複除去する。二つの山をそれぞれ挟む交互部分の幅が $w,v$、長いランの本数が $h_a,h_b$ のとき、`theta_add_both` は基礎集合に
$\max(0,\lfloor w/2\rfloor-h_a)+\max(0,\lfloor v/2\rfloor-h_b)$
を同時に加算する。基礎集合の各語で両文字の内部ラン長がそれぞれ一定であることを仮定する。片側で作る語に bb がなく、他方の語には bb があるため両群は交わらない。`two_mountains_bound` は二つの山・単色因子・交互因子の存在を仮定し、基礎集合も構成する。

## 09　素数円

[原稿](../../research-round-17/09-prime-circle/prime-circle.tex)の三部分を分けて証明した。

- [Kernel.lean](Workshop17/Kernel.lean) では局所因子 $p\mathbf1_{x=y}-1$ を使い、合同条件の部分集合展開、置換によるエネルギーの不変性、有限ブロックの誤差評価を整数上で示す。部分集合を約数と読むには法が相異なる素数であることを使う。
- [Sieve.lean](Workshop17/Sieve.lean) は正整数の切断値 $y$ を用いる。$1<F\le3n^2$、平方自由性、$y$ 未満の素因数がすべて重みのリストに入ること、分母を払った正値不等式から、相異なる1〜3個の素数の積であることを導く。実数の切断値を丸めたときに個々の重みが正のままとは主張していない。
- [Splice.lean](Workshop17/Splice.lean) は余り $t$ 対をまとめて処理する。順に $(L_0,R_{v_i})$ を $t$ 対、$(L_0,R_1)$ を1対、$(L_{-1},R_1)$ を $t$ 対、$(L_{-1},R_0)$ を1対、$(L_{u_i},R_0)$ を $t$ 対とする。式 (6) の反復に必要な $5t$ 対が $3t+2$ 対になり、$t\ge2$ で短くなる。最悪時の最短性は3つの適合条件だけを仮定して補助組を2種類に限定した場合で、数論的な適合関係一般についての最短性は未確定。
