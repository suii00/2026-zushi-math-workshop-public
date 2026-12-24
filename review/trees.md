# 13　木の半分下界と初期穴による差

[REGS 2013 の Problem 2](https://dwest.web.illinois.edu/regs/foolsol.html) は、初期穴と合法手順を選んで残せる最大駒数 $F(G)$ を独立数 $\alpha(G)$ の半分で下から押さえられるかを問う。[原論文 §1](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=3) の有限単純無向連結グラフのうち、ここでは2頂点以上とする。1頂点まで拡張すると $F=0,\alpha=1$ になる。

**原問に近い A は全木での厳密な不等式。独立して最も薦めたい S は後述の辺削除の頻度。** 一般の連結グラフについては未解決である。[de Wiljes–Kreh の総説 §7.1](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=122) は2021年12月までの結果を基に一般下界を課題に挙げる。[今回の文献照合](../research-round-21/solitaire/literature.md)でも全木・単閉路全体に同じ下界を示す先行箇所を確認できなかった。AI による再検証であり、人による査読と優先権の確定は残る。

## 全木定理が与えるもの

穴を $v$ に固定した値を $F(T,v)$ とする。[全木定理](../sprint-p13/proof_edge_sum_trees.md)の要点は、隣り合う二つの初期穴候補の値を足すことである。全辺 $uv$ で和は $\alpha(T)$ 以上。さらに各頂点 $u$ について、ある隣点 $v$ では和が $\alpha(T)+1$ 以上になる。従って $2F(T)\ge\alpha(T)+1$。特に固定穴では半分を割り得る一方、初期穴を選ぶ自由がこの厳密な差を生む。

[Lean の定義](../lean/problem13-all-trees/Graph.lean) は到達可能な独立集合の最大サイズである。穴のある連結盤なら、隣接駒を含む占有成分の境界から穴へ跳べるので、独立と終局が同値になる。[AllTrees.lean](../lean/problem13-all-trees/AllTrees.lean) の `main_induction` は上の二命題 P1・P2、指定穴の $2F(T,v)\ge\alpha(T)-1$（P3）、隣接二穴の下界 D2、指定一穴と隣接二穴の和の下界 D3 を同時に扱う。`all_trees_strict_bound` と `corollary_L1` を含めて依存公理は `propext`、`Classical.choice`、`Quot.sound`。任意の二穴に対する[別の定理2](../sprint-p13/proof_unicyclic_cactus.md)や辺和の等号例の完全分類は、この Lean 定理の範囲外である。

## 直径4の木での訂正

[既報の厳密式を独立に導き直す](../lean/edge-loss/DiameterFour.md)と、各 $\alpha\ge3$ での最小値は $\alpha-1-\lfloor(\alpha-1)/6\rfloor$ となる。Beeler–Walvoort の第4節末尾と後続文献に現れる下界 $5/6$ は、同論文の十点の例でも破れる。五点の道の比 $2/3$ はゲームから Lean で検証した。これを除く最小比は $5/7$。等号分類の数値部分も Lean、一般の手順は手証明。厳密式は既報で、訂正の初出は未確認。

## A　一頂点を消すと森になる全ての盤

**第21巡の定理。** 2頂点以上の連結グラフ $G$ で、ある頂点 $r$ を消すと森になるなら、$2F(G)\ge\alpha(G)$。その頂点が切断点かどうかは問わない。[英語での証明](apex.md)・[検算器](apex.py)。一般化した部分は手証明で、優先権は未確認。

一番難しいのは $G-r$ に木 $T$ が一つだけ残る場合。$r$ の隣点が二つ以上なら、どの隣点 $x$ を選んでも、別の隣点を初期穴にし、$x$ から $r$ を越える一手で $T$ にその穴を作れる。もしどの $x$ も得点が足りなければ、[木の証明 Part 2](../sprint-p13/proof_edge_sum_trees.md) の等号条件により、各 $x$ は葉を束ねてほかの部分と一本でつながる頂点か、次数2の頂点に隣接する葉に限られる。前者が離れて二か所あれば、三手で両方の葉を全て救い、間の木に一つの穴を渡せる。後者でも葉とその隣点を除くと、前者が二か所見つかり、四手で処理できる。隣り合う場合と小さい木は英文中で別に扱った。

9頂点までの木への追加7,448通りを調べると、一手で指定穴の木に移る方法だけでは足りないものが7通りある。全手順で下界を割るものは0、等号は4閉路の1通り。同じグラフが複数の追加方法で現れ得る。$r$ の隣点が一つなら $G$ 自体が木である。

### 切断点のときの短い証明

**今回の補足。** 連結グラフ $G$ に切断点 $r$ があり、$G-r$ が森なら $2F(G)\ge\alpha(G)$。閉路が複数あってもよい。

$G-r$ の孤立点を $s$ 個、非自明な木を $T_1,\ldots,T_t$ とし、$A=\sum_i\alpha(T_i)$ と置く。$\alpha(G)\le s+A+\mathbf1_{s=0}$。$s>0$ なら $r$ を孤立点と交換できる。各木で $r$ の隣点 $x_i$ を一つ、さらに木の中で P2 を満たす $x_i$ の隣点 $y_i$ を一つ選ぶ。

$r$ が穴で二つの木が満杯のとき、$y_i\to x_i\to r$、$x_j\to r\to x_i$ の二手で $r$ は再び穴になり、各木の穴は $y_i,x_j$ となる。逆の役割なら $x_i,y_j$。よい方を取ると P2 からこの組の残存数の2倍は $\alpha(T_i)+\alpha(T_j)+2$ 以上となる。最後は各木の内部だけで遊ぶ。$r$ との辺がほかにもあっても、最後に $r$ が空なので終局の独立性に影響しない。

- $t=0$ は星。$t$ が正の偶数なら $r$ を空けて全て組にし、$2F\ge 2s+A+t$。
- $t$ が奇数なら $x_1$ と異なる $r$ の隣点を初期穴 $h$ に取る。切断点なのでそのような点がある。$x_1\to r\to h$ で $T_1$ に穴 $x_1$ を作り、ほかの非自明な木を組にする。P3 より $2F\ge 2s+A+t-2$。$t\ge3$ なら十分で、$t=1$ なら切断点の仮定から $s\ge1$ なのでやはり十分である。

単閉路グラフで閉路外に頂点があれば、枝の付いた閉路頂点がこの $r$ になる。閉路単独は[原論文の定理3.5](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=6)に従う。これで[従来の定理1](../sprint-p13/proof_unicyclic_cactus.md)の自由穴版が得られる。従来の議論が狙う特定の閉路頂点を穴にした保証はこの短証明からは出ない。[半径3の証明](../problems/13-fools-solitaire/radius-three.md)で使われた組み方を、全木の P2・P3 で再利用した。

## A　最小頂点被覆と半分下界

[任意の最大独立集合からの一般下界](../lean/edge-loss/General.md)は $n\ge2$ の全連結盤で $F\ge2\alpha-n+1$ を与える。$K_{2,t}$ で等号となり、$3\alpha+2\ge2n$ の範囲で半分を保証する。最小頂点被覆の内部を[連結な領域で処理する方法](../lean/edge-loss/Inside.md)を、成分を結ぶ森を使って拡張した。別の成分へ穴を送るときの一駒を後の被覆から差し引く点が鍵である。[準備後の見積り](../lean/edge-loss/EdgeLoss/Incident.lean)は Lean、そこまでの構成は手証明と六点までの全連結盤などの検算。既報との一致は未確認で、半分下界の残る範囲は独立数が小さい側である。

[独立な駒を三手以内の応答で守る](../lean/edge-loss/Cover.md)と、$n\ge2$ の全連結グラフで $2(\alpha-F)\le\max(0,3(n-\alpha)-4)$。従って $3n\le4\alpha+4$ で半分下界が従う。閉路の多い盤でも使え、さらに辺削除の頻度で同じ最大独立集合を二通りの終局で比較する根拠になる。途中局面の係数 2 は初期穴を指定した六頂点の木で鋭い。長さ二の道を覆えば自由穴では係数を $3/2$ に下げられる。上の一般下界はこの係数を 1 に下げる。係数 $3/2$ の [Lean 検証](../lean/edge-loss/EdgeLoss/Reserve.lean)がある。照合範囲で同じ既報は未発見。

## 他の成果の位置付け

- **A　初期穴別のバナナ木。** [de Wiljes–Kreh の定理4.5と §5、pp.83–85](https://www.the-ica.org/Volumes/90/Reprints/BICA2019-23-Reprint.pdf#page=22)は等しい葉数・自由穴の厳密値を与え、葉数の一般化と穴指定を今後の方向に挙げる。[全枝に外葉がある場合](../problems/13-fools-solitaire/notes.md)は葉数の合計 $K$、枝数 $d\ge3$ に対して根・外葉で $K+\lfloor d/2\rfloor$、途中で $K+\lfloor(d-1)/2\rfloor$。[短枝も混ぜた公式](../problems/13-fools-solitaire/mixed-branches.md)では、奇数本で穴の違いが現れる条件まで特定した。重みの上界と達成手順が対応する。[Lean](../lean/problem13-banana-local/README.md) は圧縮した局面上の重み、偶奇と強制手を検証する。全体の最適性は手証明と有限手順の検査による。
- **B　構成に追加条件を課す木。** [第1巡](../research-round-1/13-16/results.md)の直径7の188木、[第2巡](../research-round-2/geometry-graphs/report.md)の中央辺を一度だけ使う接合、[第3巡](../research-round-3/graphs-geometry/report.md)・[第4巡](../research-round-4/geometry/13/proof.md)の枝挿入は境界の駒を制御する方法として残る。[第6巡](../research-round-6/geometry/README.md)の二枝の厳密値 $\alpha-1$ は葉を各5枚までに縮める手証明と25組の有限判定の組合せ。[第7巡](../research-round-7/geometry/README.md)から[第8巡](../research-round-8/geometry/README.md)・[第9巡](../research-round-9/geometry/README.md)・[第10巡](../research-round-10/geometry/README.md)は根を終局でも占有する構成に価値がある。[混在腕1,966例](../research-round-10-nov29/geometry/README.md)は有限検査である。
- **B・C　一般化の候補。** [葉ブロックの定理1](../sprint-p13/proof_block_cut_reduction.md)は条件付きで有用。二連結ブロック上の H1・H2 に加え、小さい連結誘導部分グラフで L1・辺和・P3 が要る。§4 の障害は今の合成法の限界で、仮定から結論が論理的に導けないという証明にはなっていない。[二部グラフの単一穴の歩行条件](../sprint-p13/proof_2conn_bip_and_delta3.md)は十分条件で、26頂点の失敗例が否定するのは固定した側・穴で1個減まで達するという強い条件。全カクタスや全二連結グラフの半分下界は残る。
- **D　旧稿の修正。** 全木の Part 3 Case 1b は二穴 $u,v$ のとき空の $v$ を飛び越えていた。修正版では小さい木の D3 と二通りの合法手を組み合わせる。Lean 側には別に `prove_D3_case1b` がある。[別証明の試行 §3](../sprint-p13-newproof/sprint_report.md)の終局の重なりを制限する予想は探索段階。末尾の頂点追加の推論は隣点が複数では破れる。道 $1,2,3,4$ の中央二穴候補からの終局は順に $\{3\},\{2\}$。交わりは空でも、新頂点を2と3に結ぶとどちらも延長できない。新頂点の隣点集合は最大独立集合 $\{1,4\}$ を避けている。

## S　一辺だけを消すとき、黄金比が現れる理由

[原論文 §5 (i)・(ii)、p.479](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8) はどれだけ減るか、そのような辺のある盤の割合がどうなるかを問う。最大値の低下を「損失」と呼ぶ。

1. **B　存在とその個数。** [第11巡 Open Math OS §1・§3](../research-round-11/os-results/side-questions-graphs-geometry/proof.md)の三角形の二頂点に葉を付ける例は、独立数を保って1だけ下がる。削除後、最大独立集合の補集合に駒が二つあっても隣り合わない点が効く。旧記述「唯一の極大」は「唯一の最大」に訂正した。一方、[Loeb–Wise 定理2.2と原論文定理3.3を合わせる](../research-round-21/solitaire/literature.md)だけで、全ての $n\ge4$ に少なくとも $\lfloor n/2\rfloor-1$ 型がある。別の問いである直積 $K_m\square K_m$ の超過量 $m-1$ と比 $m$（$m\ge3$）も同じ著者の定理3.4の直接の系。
2. **A　最悪の場合。** [第13巡](../research-round-13/edge-deletion-exact.md)では二頂点に枝を $m$ 本ずつ付け、損失 $\lceil(2m-2)/3\rceil$ を得た。[第15巡の拡張](../research-round-15/geometry/handoff-13.md)では左右の枝数を $p,q\ge1$、各枝の葉を2枚以上、葉総数を $L$ として、削除後は $L+\lfloor(5-p-q)/3\rfloor$。左右差1以内で $p+q=3k$、全枝2葉なら $9k+3$ 頂点で損失はちょうど $k$。枝の重みが一手で増えないことと、枝3本の繰り返し操作が対応する。最小頂点数は不明。[別の3変数族](../research-round-15/graphs_geo/p13_drop2_verify.py)も独立数を保って2だけ下がり、$n\ge10$ で $\lfloor(n-8)^2/4\rfloor$ 型がある。第15巡の一覧で非有界性を未解決とした箇所を訂正した。
3. **S　どれほど珍しく、どんな形か。** [第13巡の極限0](../research-round-13/density.md)からさらに、[第21巡の原稿・図・検算](../research-round-21/solitaire/README.md)では減衰速度と、条件を満たす盤の典型形まで導いた。削除前後とも連結、損失が固定した $k\ge1$ 以上となる辺がある非同型盤の割合の二進対数は $-n\log_\varphi n+O_k(n)$。$\varphi$ は黄金比。中央からの駒の補給と逆向きの重みが同じ距離を選ぶ点が最も面白い。[Lean による別証明](../lean/edge-loss/README.md)は合法手の定義から定理1・2までを含む。中央部に空きを先に確保する方法と、同型類の数を近傍の多重集合で抑える方法を使った。人による再査読では、原稿と形式化での仮定の違い、分母に数える同型類、損失を生む全ての辺への量化を確認してほしい。

### 続編の評価

**S　全ての形を数えたときの振動。** [一駒以上失う全体での式](../lean/edge-loss/Oscillation.md)をこの続編で最も重視する。構成例の丸めに現れた振動が全体を足し合わせても消えず、独立数まで残せない盤の数にも同じ項が現れる。任意の指定根について[全ての葉をある最大独立集合に入れる](../lean/edge-loss/LeafTree.md)段階で、必須点の同時削除には[反例](../lean/edge-loss/Forced.md)があった。接続を保留して森を選ぶ証明に変えた。次の[補給費用の帰納法](../lean/edge-loss/TreeWords.md)は基底を要求語と実際の跳躍で別々に確かめ、帰納段階の不等式を Lean で証明した。人の査読では、取り置きの穴の維持と根を外す前後の非同型数を特に確認してほしい。定理全体の形式化、初出の確認は残る。

**端部まで特定できる。** [続編の形の定理](../lean/edge-loss/Rigidity.md)は、一駒以上の損失を生む全ての辺について、削除後の低次数部分に余分な辺が一本もないところまで決める。有限証明で残った四配置のうち、三つが道だった。独立集合を選び直すことでこれらも除外できた。一般部は手証明で、二駒以上を失う盤だけでの典型形は未解決である。[個数のより精密な評価](../lean/edge-loss/Finer.md)では、切断条件を固定せず、違反した盤の少なさで費用を相殺した。非同型数で階乗の比が効く精度に達した点に価値がある。[境界を含む式](../lean/edge-loss/Boundary.md)では、余った駒を使い切れるかを接続先二点への隣接で四群に分け、補充の組を完全マッチングで確保した。フィボナッチ数の間隔よりはるかに小さい対数幅のずれが二乗の係数に現れる。位相に関して一様な手証明で、新規性と人の査読は未確認。

**小さな端部への転換。** [五頂点の道に近道を一本加える](../lean/edge-loss/Fork.md)と、指定した二ハブの一族を全て合わせた数を、一駒の損失では指数的に超える。非同型数での違いがちょうど九頂点分になる点と、二本の腕の四状態の重みから完全グラフの厳密値まで出る点が面白い。65 組の独立な探索で境界を確認し、一般には手で証明した。上の全体の式で二次項まで最良と分かった。人による査読、初出は未確認。

**S　対数から個数への移行。** [相対誤差の式](../lean/edge-loss/Relative.md)は、独立数と接続先への最小交差数の同時分布を使う。最後の群の成功確率が小さい場合も扱えるように、不成立確率同士の差を避けた。短い腕の交換があるので標識付きの割合は非同型の約半分になり、この差は対数の漸近式だけでは見えない。一般部は手証明。候補を検査する順序と、盤の自己同型を考慮する箇所に特に査読を要する。

**損失の大きさと辺数は別の問題。** [近道の一意性](../lean/edge-loss/Multiplicity.md)では、独立数に届かない盤と損失を起こせる盤の個数の比を求めた。密な部分の内部だけに加えた辺が有効となる可能性を消すため、必要な補給量を余り 0 まで詰めた点が重要である。複数辺の例外の割合は $O(1/\log n)$ まで、二駒以上の例外は指数的に小さい。位置の分布を含めて一般部は手証明である。[二本の例の計算](../lean/edge-loss/Double.md)では、道の最後の低点で二通りの削除ができる確率を求めた。整数境界の外では二項分布の分布関数が現れ、一本性の誤差の次数が最良だと分かった。

**二次項で振動する族。** [二つのハブと密な遠端の手証明](../lean/edge-loss/Profile.md)では、損失を生む盤のうち一族の非同型数の二次項を連続な周期関数として決定した。構成の下界に現れた振動が、枝の本数と道の偶奇を合わせた上界にも残る点に価値がある。特に [三番目の重み](../lean/edge-loss/Third.md)が必要となる場合は、遠端から一点を外してその隣点の選択を数えると、対数の同じ桁が得られる。正しさについては、上下の同型の扱いを分け、一部の境界例を全手探索で確かめた。一般証明は人による査読前で、二駒以上での同型類全体への拡張と既報の網羅的な確認が残る。

**S　損失の大きさと珍しさ。** [頻度の続編](../lean/edge-loss/Next.md)では、正の損失を生む辺がある同型類のうち、$k$ 駒以上失える割合を調べた。十分大きな n で、2 から実際の最大損失まで、割合の逆数の二進対数は一様に $\Theta(kn)$。[主張と量化](../lean/edge-loss/EdgeLoss/FullTail.lean)は 35 以上で Lean で検証した。[二駒への拡張](../lean/edge-loss/Omit.md)には有限計算と手証明も必要である。ここを推す理由は、極端な構成が存在することと、普通は小さな損失で済むことを一つの評価でつないだからである。特に[跳び返しの補題](../lean/edge-loss/EdgeLoss/Parry.lean)は盤の形を問わず、近くの駒を一つ使って遠方の脅威を一つ減らす。係数の差は大きく、二駒以上の固定 k の剰余の収束は分からない。

最大損失の係数 $1/9$ は第13・15巡に先例がある。今回の[道と遠端を持つ構成](../lean/edge-loss/EdgeLoss/Tight.lean)で新たに比較できるのは、削除前の厳密値と、指定した辺の削除後に失う数の上下界である。全グラフの最大値の係数を決定したという読み方はできない。

**A　重みを全て調べても届かない。** [補給の問題](../lean/edge-loss/Delivery.md)では、全補給点を入口につなぐと、実際の到達判定にはマッチング数、単調な非負の重みでの判定には分数頂点被覆数が出る。十二頂点で差が見え、この型での最小性も形式化した。初期穴一つという制約を外した問題である。独立した短い解説に向くが、先行研究における別形式の到達判定との照合は残る。入口との接続密度の境目 $1/\varphi$ は、指定した条件での到達半径の漸近補正に関するもの。いずれも AI による研究で、人による査読は未了。

## A　どの頂点も一度通る道が最高得点を決める

[第17巡の定理2・3](../research-round-17/13-solitaire/subdivision.md)。連結単純グラフ $H$ に $n\ge2$ 頂点、$m$ 辺があるとし、各辺に一つずつ点を入れた盤を $S(H)$ と書く。深さ優先探索と子の組分けにより $F(S(H))\ge\alpha(S(H))-\lfloor n/2\rfloor\ge\lceil\alpha(S(H))/2\rceil$。さらに $\delta(H)\ge3$ なら $F(S(H))\le m-1$ で、等号成立と $H$ にハミルトン路があることが同値。旧頂点と細分点を別々に数えると、上端に達する手順では細分点の穴が一つしか許されず、その移動の順序に道が現れる。

[Lean 定理3](../lean/round17/Workshop17/Solitaire.lean#L616-L625)は初期穴、合法手、終局を含む到達可能性と全到達値の上界を併せて最適性を定義し、この同値を示す。定理2の深さ優先探索と計算量の帰着は手証明。[Munaro (2016)、定理22・23、p.12](https://pureadmin.qub.ac.uk/ws/portalfiles/portal/186487218/paper.pdf#page=12)の入力条件を照合した。定理5では19頂点の部品で高々4の閉路を避け、平面二部、両部の次数が2と3、内周10以上でも等号判定が NP 完全となる。系6の指定辺版とは制限が異なる。部品の端点3組、2〜6頂点の連結ラベル付き $H$ 全27,475例での下界、最小次数3以上の4〜5頂点27例での最適値を[再現](../research-round-17/13-solitaire/verify.py)した。この条件での先行例は未確認。

**B　上端からの差。** [第18巡の組別計数](../research-round-18/geometry/matching13.md)、[第19巡の欠辺のある場合](../research-round-19/geometry/dense13.md)を経て、[第20巡](../research-round-20/geometry/degree13.md)では $H$ が部の大きさ $r\le t$ の二部グラフ、最小次数3以上、異なる部の全ての非隣接対の次数和が $t$ 以上なら $F(S(H))=m-\lceil(t-r+1)/2\rceil$。余った頂点を対にして扱う点がハミルトン路だけでは説明できない部分である。小例と実装を再生したが、一般の最適値や文献上の優先権は未確認。


## 追試

Python 3.12 の標準ライブラリで以下を実行できる。[木の独立検査](tree_moves.py)では葉を一つずつ加え、根の候補を全て取った最小の括弧列で同型を除き、2〜11頂点の435型で五つの不等式を全て確認した。[単閉路の独立検査](unicyclic.py)は根付き木の環状列を回転・反転でまとめ、自己同型群の位数から戻したラベル付き総数を根指定森の公式と照合する。3〜10頂点の非同型1,040例で半分下界を確認した。バナナ木では全探索と達成手順がそれぞれ31木526穴、61木891穴で一致した。

```sh
python3.12 -B review/tree_moves.py
python3.12 -B review/unicyclic.py
python3.12 -B review/apex.py
python3.12 -B problems/13-fools-solitaire/verify_banana.py
python3.12 -B problems/13-fools-solitaire/verify_mixed.py
python3.12 -B problems/13-fools-solitaire/verify_radius_three.py
python3.12 -B problems/13-fools-solitaire/verify_radius_palette.py
python3.12 -B research-round-6/geometry/root13.py
python3.12 -B research-round-9/geometry/many_arms13.py
python3.12 -B research-round-10/geometry/depth13.py
python3.12 -B research-round-11/local-checks/check13_ed.py
python3.12 -B research-round-15/graphs_geo/p13_drop2_verify.py
python3.12 -B research-round-15/geometry/asymmetric13.py
python3.12 -B research-round-17/13-solitaire/verify.py
python3.12 -B research-round-18/geometry/matching13.py
python3.12 -B research-round-19/geometry/dense13.py
python3.12 -B research-round-20/geometry/degree13.py
(cd lean/problem13-all-trees && lake build)
```
