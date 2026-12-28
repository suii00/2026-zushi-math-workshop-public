# 第30巡　問題13で閉路の間に穴を送る

2026年12月29日。[ずしフェスの原問](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/)では一穴からの残数を問う。ここで進めたのは[一辺を消した損失の指数](../lean/edge-loss/Slope.md)を決める派生問題である。一般の範囲は引き続き [$7/2+1/2410\le\gamma\le5$](../research-round-29/paired/Paired.md)。**頂点の重ならない偶閉路で全点か一点を除く全点を覆え、独立数が点数の半分の切り上げなら、全ての根で $5d\le n$ を得た。** 全点を覆える場合には $5d\le n-3$ まで強まる。

まず[二十四点での十三手](SixSquares.md)で、次の四角形から駒を受け取ると穴が一つ減る様子を追える。[任意の長さの鎖](AllChains.md)では、端の接点を根にして五個目から超過が一になる。主定理は[全点を覆う場合](LongCycles.md)と[一点を残す場合](Hub.md#5偶数点と奇数点を合わせた結論)に分けて示した。

## 記号と判定条件

$n$ 点の有限単純無向連結グラフで、独立数を $\alpha$、被覆数を $\tau=n-\alpha$ とする。通常手 O は相異なる三点の道に沿って $110$ を $001$ にする。満杯から始め、根 $x$ では補給 C、除去 D、隣の駒と一緒に除く U、隣の穴への移動 L も許す。独立な配置で終わる。

* $m=\min(O+D+U+L)$、$d=m-\tau$ とする。$\gamma=5$ の必要十分条件は、全ての盤と全ての根で $5d\le n$ となることである。[四角形に一葉を付けた五点盤](../lean/edge-loss/UnicyclicSharp.md)では葉を根にして等号になる。
* $a=\min(O+2U)$ と置く。全ての盤と全ての根で $5(a-\tau)\le n$ も[同値](../research-round-29/spectrum/Budget.md)である。各盤で $a=m$ と仮定してはいけない。
* $F_x$ は指定した一穴 $x$ から通常手だけで残せる最大駒数である。原問で穴を選べる場合の[半分下界](../lean/solitaire-half-audit/README.md)と、ここで全ての根に求める条件は区別する。

## どこまで証明したか

| 仮定 | 結論 | 根拠 |
|---|---|---|
| 全点が独立集合と交互に進む $h$ 本の閉路に分かれる | $d\le h-1$。特に次数三以上の正則二部盤なら $d\le\lfloor n/6\rfloor-1$ | [閉路ごとに穴を一つ残す手証明](AlternatingFactor.md) |
| 全域二因子があり $\alpha=n/2$ | $5d\le n-3$、$5(a-\tau)\le n-3$、$5(\alpha-F_x)\le n+2$。最大独立集合を先に一つ指定できる | [九行による帰納法](LongCycles.md)と[六閉路](Hexagons.md) |
| 偶閉路で一点 $w$ だけを除く全点を覆え、$\alpha=(n+1)/2$ | $5d\le n$、$5(a-\tau)\le n$。$w$ が複数の成分をつないでよい | [一点から来る操作を表す六つの行](Hub.md) |
| 交互偶閉路を木に沿って一点ずつ介して結び、各中継点が $I$ に入る。長さ16以上の各閉路では接続位置は三か所以下 | 中継点の数によらず $5d_I\le n-4$。初手の U の後は通常手だけ | [同じ点に来る枝を二つずつ組にする](Connectors.md) |
| 偶閉路で全点を覆える $\alpha=N/2$ の $N$ 点連結盤の指定最大独立集合の外だけに、互いに隣接しない $t\ge1$ 点を結ぶ | 元の根で $5d\le N-3$、追加点の根で $5d\le N+1\le N+t$ | [追加点から始める場合](LongCycles.md#7閉路に入らない点がある場合) |
| 任意の盤で $a$ を求める | U を省ける。新葉を根にすれば元の盤で D を禁じた手数に等しい | [補給と単独除去](NoU.md) |
| 同じ点に葉を追加し、その一枚に根を移す | $n-5d$ の最小は追加数一〜五枚で決まり、各枚数が必要 | [葉の間で往復する手順](leaves/LeafTransport.md) |
| 指定した五点の木を $s$ 本、各一本の辺で新しい根に結ぶ | 根を越す手を $K$ 回までにすると $a=\max(\lceil7s/3\rceil,3s-K)$ | [枝間の跳躍回数](ArmPrice.md) |
| 各枝を局所の根で二手以内で解け、新しい中心根に各一辺で結ぶ | 中心で $a-\tau\le n/15$。この率に近づく列がある | [枝の混合と二つの価格](MixedArmPrice.md) |

## 輸送の議論をどこで使えるか

[Fabila-Monroy ほかの補題 1.1 と命題 4.1](https://arxiv.org/html/2612.12351v1)では、個数を固定した駒を隣の穴へ滑らせる。木なら各辺を切ったときの駒数差の絶対値を足せば最短距離になる。[前巡](../research-round-29/spectrum/Transport.md)の補給を消した盤では、例えば一方の葉から根を越えてもう一方の葉へ、費用一で移れる。木の二辺を別々に数えると二になる。[今回の整数流の公式](CutTransport.md)では、飛び越す頂点に仮想点を置いてこのずれを解消した。両端の配置を指定した移動区間に適用できる。

駒の数が減る手を入れると、境界の穴がいつ必要になるかも問題になる。閉路の証明では、親に求める操作を順序付きで五通りに絞った。外からの最初の操作を U だけにできれば、最後に $g$ 駒を残すまでの手数は $n-g-1$ である。全点を覆う場合には、各部分で足し合わせられる得点 $f=n-5(n/2-g)$ を $-2$ 以上に保つことで、$n-5d\ge f+5\ge3$ を得た。四角形が何個あってもよい。全ての盤にこの分割を仮定することはできない。次は、閉路の外の二点から来る手順が同じ閉路で合流するとき、各子に必要な穴をどの順に確保できるかを問う。[各辺を一点ずつ介してつなぐ木](Connectors.md)ではこの合流を処理できた。三つ以上の閉路を一点でつなぐ箇所が複数あるときが残る。

## 追試

各稿に仮定、有限検査で調べる範囲、期待する出力と一般の点数への論証を記した。このディレクトリから Python 3.12 の標準ライブラリで実行する。

~~~sh
python3.12 -B check_alternating_factor.py
python3.12 -B check_long_cycles.py
python3.12 -B check_hexagons.py
python3.12 -B check_physical_cycles.py
python3.12 -B check_hub.py
python3.12 -B check_connectors.py
python3.12 -B check_six_squares.py
python3.12 -B check_chain_bound.py
python3.12 -B check_any_chain.py
python3.12 -B check_cut_transport.py
python3.12 -B check_no_u.py
python3.12 -B check_arm_price.py
python3.12 -B check_mixed_arms.py
python3.12 -B leaves/check_leaf_transport.py
~~~

九行と追加六行の帰納法、四角形の鎖での任意終点の下界では有限検査が証明の一部である。物理的な手からの境界遷移の照合と、残る40入力の直接検査の再計算は別検算である。AI による調査、導出、検証であり、今回の結果の初出の確認、人による査読、Lean での形式化は未了。
