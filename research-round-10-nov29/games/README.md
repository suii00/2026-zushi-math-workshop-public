# 第10巡　ゲーム・数列（問題01・03・09・11・12）

| 問題 | 第10巡の検証内容と結果 | コード・ログ |
|---|---|---|
| 01 Circular Nim | $b\le 7$ まで対角周期・開始点・幅を拡大し全137,088境界式を通過。$P(b)=(1,2,4,8,8,16,16,16)$ であり、$b=5$ での周期倍増は3個の極値スライス `(1,b,1,e)` ($e\in\{1,2,3\}$) だけが駆動することを特定。 | [circular01.cpp](circular01.cpp) ・ [circular01.log](circular01.log) |
| 03 Global Fibonacci Nim | $(3,4,c)$（$0\le c\le 1000$）を全計算（$\le 60$ は第9巡の 477/34,593/4,641 と一致）。$(3,4,c)$ は必敗0、直接P手7個、上限依存994個で常に最小必勝手 $k^*(c)\in\{1,2,3\}$。Zeckendorf 展開で $z_{\min}=2\Rightarrow 2$、`[1,3,...]`$\Rightarrow 3$、他 $\Rightarrow 1$ が **1001/1001 全一致**。 | [fib_nim_34.cpp](fib_nim_34.cpp) ・ [fib_nim_34_check_rule.cpp](fib_nim_34_check_rule.cpp) ・ [fib_nim_34_rule.log](fib_nim_34_rule.log) |
| 09 Sunの素数円 | 奇偶両列を $n=1000,1001$ から **$n=2000, 2001$**（各500段、全辺 $ab-1$ 素数検証済み）へ延長。最小両立辺数は 10（$n=1281$）と 13（$n=1122$）、平均比率 $\approx 1.99\%$。一方、弧反転なしの単純2辺細分は偶奇障害で 0/500 段しか成立しないことを証明。 | [prime_circles10.cpp](prime_circles10.cpp) ・ [prime10.log](prime10.log) ・ [circle-2000.txt](circle-2000.txt) ・ [circle-2001.txt](circle-2001.txt) |
| 11 Stanley数列 $S(0,4)$ | $k=131,072$（$a_{65536}=118,015,337$、$a_{131072}=549,072,914$）まで生成し、$16\le k\le 65,536$ の全 **65,521** 点で $\mu_{2k}-\mu_k \ge 607/9990$ を確認（$k=65,536$ では増分 `1.82095` に跳躍）。第3巡式の最小分割数 $M^*(k)$ を算出し、$32,768$ で $M^*=128$ だが $65,536$ では $M^*=32$ に戻ることを実測。 | [stanley11.cpp](stanley11.cpp) ・ [stanley11_blocks.cpp](stanley11_blocks.cpp) ・ [stanley11.log](stanley11.log) ・ [stanley11_blocks.log](stanley11_blocks.log) |
| 12 Van Eck数列 | $10^7$ 項まで延長し全51件の記録更新を抽出（$10^6$ 超の新規10件はすべて認証、計45/51）。第9巡の文字別 Bonferroni 下界 `lb_bonf > 0` が「証人文字の距離 $d$ 等値対が唯一の出現（`pairs_w == 1`）」と **51/51 全件同値**であることを証明し、失敗6件の構造を特定。 | [vaneck12.cpp](vaneck12.cpp) ・ [vaneck12_check.cpp](vaneck12_check.cpp) ・ [vaneck12.log](vaneck12.log) ・ [vaneck12_check.log](vaneck12_check.log) |

## 再現コマンド

```sh
c++ -O3 -std=c++17 research-round-10-nov29/games/circular01.cpp -o /tmp/circular01 && /tmp/circular01
c++ -O3 -std=c++17 research-round-10-nov29/games/fib_nim_34_check_rule.cpp -o /tmp/fib34 && /tmp/fib34
c++ -O3 -std=c++17 research-round-10-nov29/games/stanley11_blocks.cpp -o /tmp/stanley11_blocks && /tmp/stanley11_blocks
c++ -O3 -std=c++17 research-round-10-nov29/games/vaneck12_check.cpp -o /tmp/vaneck12_check && /tmp/vaneck12_check
```
