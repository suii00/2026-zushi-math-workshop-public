# 第32巡　穴の回数と、終点に残す駒の選択

2026年12月30日。[第31巡](../research-round-31/README.md)からの継続。[ずしフェスの問題13](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/)と [REGS Problem 2](https://dwest.web.illinois.edu/regs/foolsol.html) の自由な一穴からの不等式 $2F\ge\alpha$ は二点以上の連結盤で[外部の公開証明](../lean/solitaire-half-audit/README.md)がある。ここでは指定根に操作を加えた派生問題を扱う。

[評価と次の問い](Review.md) · [数表と Lean の追試](Verify.md) · [全盤での係数](matching/Odd.md) · [指定穴での最良値](counter/Sharp.md) · [倍と半分の手](counts/Dyadic.md) · [包含](counts/Progressions.md)と[一致](counts/Equality.md)

**S 確定なし。** 候補とした五件は暫定 A。既報のどこを超えるかと、独立に確認できた範囲は[個別評価](Review.md#3独立の発見の評価)に記した。

## 一般評価

有限単純無向連結グラフ $G$ の点数を $n$、独立数を $\alpha$、最小頂点被覆数を $\tau=n-\alpha$ とする。指定根 $x$ で満杯から始め、三点の道の跳躍 O と、根での補給 C、単独除去 D、隣点との同時除去 U、隣の穴への移動 L を使う。独立な終点までの $h=O+D+U+L$ の最小値を $m$、$d=m-\tau$ とする。**$\gamma=5$ は未解決**。第32巡の[一般下界](matching/Odd.md)と[五点の枝による上界](../lean/edge-loss/Slope.md)は
$$
 \frac{11}{3}\le \gamma=\frac1{\sup_{G,x}d/n}\le5.
$$
[価格の変更](../research-round-29/spectrum/Budget.md)と [U の除去](../research-round-30/NoU.md)により、全ての盤で $a=\min(O+2U)\le\tau+n/5$ を示してもよい。一つの盤で $m=a$ と置くことはできない。

## 確認した結果

* [根を消した判定と、収支だけでは失う手数](counter/Balance.md)（B）。有料の跳躍回数を指定すれば、正の流入と互いに素な集合からの独立な代表選択で、無料手と終点を決められる。収支だけの最小値と $a$ の差は六点で初めて現れ、$5r+1$ 点で $r$ に達する。指定した回数で代表同士が衝突する最小例は五点六手。[検算器](counter/check_projection.py)。
* [有限容量の一入力系で、任意の座標に射影して数える](counts/Count.md)（A）。指定操作のほかに各点の単独補給・消費を許す。両端と追加回数の任意の一部だけを見たとき、実現可能な値の組を入力の二進桁数の多項式時間で数えられる。零流入の各極小集合の中で、最初に印を持てる点を一つ選ぶと、残りの条件が互いに素な部分に分かれる。[計数器](counts/count.py)・[直接探索との比較](counts/check_count.py)。

* [代表の選択肢の評価](counts/Project.md)と[四点の道で変わる計算量](counts/Boundary.md)（A）。有料手の回数を固定した問題は、根を除いた盤に四点の道が部分グラフとして無ければ多項式時間で解ける。四点の道の非交和だけでも NP 完全である。$2q\le\tau(G)$ なら全ての盤で代表の障害が消えるが、任意の固定 $\varepsilon>0$ について $q\le(1/2+\varepsilon)\tau(G)$ まで許すと難しさが残る。[全終点の検査](counts/check_project.py)・[帰着の検査](counts/check_boundary.py)。

* [正の流入を課した最適値の線形の誤差](counter/Weak.md)（B）。木では十二点が最小で、根付き同型を除き二例だけが五手と六手に分かれる。各枝に入口があっても、一度に同じ点に穴を二つ置く手順は短くなり得る。道の長さと葉の数を変えた枝の任意の混合を手証明で解き、$11r+1$ 点で差 $r$ を得た。[根付き木の検査](counter/check_weak.cpp)。

* [被覆数を固定した木での最大超過手数](matching/CoverTree.md)（B）。$\tau$ を固定した木で $m-\tau$ は最大 $\lfloor\tau/2\rfloor$、D 禁止では最大 $\lceil\tau/2\rceil$（$\tau=1$ のときだけ後者も零）。同じ木で同時に達成できる。全ての木への帰納には有限表の閉性を使う。[十点までの独立検査](verification/trees.py)。

* [最大マッチングで覆えない点を、一穴と二穴の得点和に加える](matching/CoverPair.md)（A）。最大マッチング数 $\nu$ が $\tau$ に等しければ、二点以上の連結盤で $f_x+\max_{y\sim x}f_{xy}\ge\alpha+n-2\nu-1$。初手 D か U の後は通常手だけで $2d\le\tau$。D 禁止の上界も含め、このクラスの被覆数ごとの最大値は木と同じ。

* [終点の補修と、別の手順の短縮](counts/PairRepair.md)（B）。第31巡の $9k$ 点の環状の盤は、唯一の最大独立集合の外に任意の辺を足しても $3d\le5k-6$。一穴からも任意の開始穴 $z$ で $3F_z\ge10k+1$。終点の衝突を手数の和に響かせない一般補題と[手順の再生](counts/check_pair_repair.py)。

* [代表の衝突を直す手数](counter/Representatives.md)（B）。候補が個別にあるという条件で最小化した $q_2$ と $a$ の差は $\lfloor q_2/8\rfloor$ 以下。衝突する代表一点ごとに有料の四手を重ならずに割り当てる。[置換と最短距離の検査](counter/check_representatives.py)。

* [切断を満たす補給点の集合の計数](cuts/Supplies.md)（A）。しきい値から最小流入を引いた不足数が $D$ 以下のとき、劣モジュラ関数の値への問い合わせ回数は最悪で $\sum_{i\le D}\binom ni$ の多項式倍の範囲に収まる。無向では多項式時間、有向ではしきい値が入力なら全点自由の強連結グラフでも #P 完全。[小例と二つの補間の照合](cuts/check_supplies.py)。

* [最大独立集合を保つ全ての辺を加えられる環状の族](counts/FullRing.md)（B）。$9k$ 点の環状の例では、最大独立集合に届く辺も含めて $5d\le n-6$、$5(a-\tau)\le n-1$。一穴も全ての $z$ で $5(\alpha-F_z)\le n-1$。十本の手順で一時的に借りる穴を使い分ける。[手順の再生](counts/check_full_ring.py)。

* [途中の駒と穴の再割当](matching/Rematch.md)（B）。各組に駒は高々一つとする。未被覆の目標外の各駒には目標側の隣点があり、そのような隣点が全て覆われていれば、目標上の駒数から、目標上の穴に割り当てられなかった目標外の駒数だけ引けばよい。既存の割当を増大道で更新できる。[原規則での検算](matching/check_rematch.py)。

* [特別な組から未被覆の目標へ交互路がない場合](matching/SpecialPairs.md)（B）。一穴と隣点との二穴の和は $\alpha+n-2\nu-3(\tau-\nu)-1$ 以上。第31巡の別の評価と合わせて $11d+4\le3n$。[全規則の再検査](matching/check_special.py)。

* [一辺で不足が二増す最小盤と、任意の枝の合成](counter/Edge.md)（B）。九点が最小である。独立数を保ったまま任意個の辺で一辺ずつ $m,m^-,a$ を二増やせる。$d/n\to1/5$ とも両立する。[八点までの全検査](counter/check_small_edge.cpp)・[局所表と手順](counter/check_edge.py)。

* [分数マッチングと安定化の選択](matching/Stable.md)（B）。交互路がない条件は $\nu=\nu^*$ に等しい。最小の安定化集合は一つの誘導部分グラフの最大マッチングが覆わない点集合に一致する。独立数と連結性を保てるなら、取り除く点を指定穴にしたとき得点和にさらに一を足せる。[検算器](matching/check_stable.py)。

* [一入力の整数回数を木と閉路に分解する](counts/Forest.md)（A）。文脈自由文法の規則別回数を実現する圧縮導出木を多項式時間で作れる。同じ文字別回数の代表語には $O(g^2+g\log(1+\ell/g))$ 規則の直線文法がある。上限のない一入力系での[構成](counts/forest.py)と[検算](counts/check_forest.py)。

* [連結性と最小安定化](counter/Connected.md)（A）。最大次数三での NP 完全性と、判定と計数が分かれる部分族。

* [安定化と葉の追加](matching/LeafStability.md)（B）。独立数とマッチング数を保って除ける各点に葉を付けるたび、三費用が一ずつ下がる族。

* [二進入力で合法列を表す直線文法](counts/SLP.md)（A、S 候補として検討中）。一入力・有限容量で実行可能な指定回数から決定的多項式時間で構成できる。二点で既に短い語のべきを並べるだけでは足りない。[費用の形式化](counts/Price.lean)。

* [普通の組を六つごとに数える全域評価](matching/General.md)（A）。二点以上の全ての指定根で $67d+24\le19n$。

* [一般評価の得点和の再検査](matching/GeneralProducts.md)（C）。候補を省かない三つのループに替えて同じ表族の閉性を再確認。

* [二個消費と直線文法の限界](counts/Threshold.md)（A）。回数を実数上で一意にしても順序の判定は PSPACE 完全。全合法列の記述長に対する無条件の下界も得た。

* [衝突の上界を改善](counter/Collision.md)（B）。$a-q_2\le\lfloor q_2/12\rfloor$。重い領域に六手を割り当て、軽い領域からは[局所的な置換](counter/check_collision.py)で隣の代表に穴を渡す。差の正の例は未発見。

* [直線文法の実装と再検証](counts/SLPChecks.md)（C）。[構成器](counts/slp.py)が選んだ列の各接頭語を[独立の検証器](counts/slp_verify.py)でまとめて確認する。指定位置の手と各手の出現位置も読める。

* [移動量の種類数と強連結性](counts/Transfers.md)（A）。途中の上限なし・回数自由で移動量が整除列をなす場合、段数に応じた長さの直線文法を構成する。強連結な二段の場合と三段の場合で計算量が分かれる。

* [一般評価の補正を十二組ごとに減らす](matching/Twelve.md)（A）。$133d+48\le37n$、指定一穴と最良の隣接二穴の残数の和も評価した。組の分解は六組での証明と共通である。

* [一か所から一か所への倍と半分だけで PSPACE 完全](counts/Dyadic.md)（A、S 候補）。強連結で正の保存量を持つときにも、到達と被覆の両方に成り立つ。[構成](counts/dyadic.py)・[検算](counts/check_dyadic.py)・[二つの収支の Lean 検証](counts/Parity.md)。

* [分数マッチング数が一減る辺で二穴を指定する](matching/Prescribed.md)（B）。両端の各一穴と二穴の三手順のうち、どの二つでも残数の和を保証する。D 禁止の手数にも適用できる。

* [D 禁止で一手増える二族](matching/DGap.md)（B）。根を含まない最大独立集合があっても $d/n$ が $1/5$ に近づきながら毎回一手余計にかかる。

* [奇閉路、偶閉路と指定辺の選択](matching/Odd.md)（A）。普通の組の数による補正を取り除き、全指定根で $2d\le\tau+(\tau-\nu)$、二点以上で $11d+4\le3n$ を示す。[全生成の再検査](matching/check_odd_pairs.py)・[数値部分の Lean 証明](matching/General.lean)。

* [倍・半分と二の冪の指定回数](counts/DyadicCounts.md)（A、量化式の帰着と合わせて S 候補）。次数三以下、強連結、保存的な系でも RecLFS は PSPACE 完全。[指定回数までの実行の再生](counts/check_dyadic_counts.py)。

* [全ての成功列での直線文法の下界](counts/DyadicWords.md)（A）。全称の各段の正逆の計算から、全割当てに対応する連続部分を取り出す。任意回の反復を許しても入力長の多項式では足りない。

* [初めに置く点と最大到達量](counts/DyadicSupport.md)（A）。一か所と二か所での計算量、流れによる縮小、使える弧が強連結なときの最大量の公式。[三点での検査](counts/check_dyadic_support.py)。

* [有向の計数における次数の境界](cuts/Parameter.md)（A）。各点の入出次数の和が $2k$ 以下なら多項式時間、$2k+1$ 以下でもしきい値 $k$ に関し #W[1] 困難。[切断と補間の照合](cuts/check_parameter.py)。

* [一入力点・一出力点の到達集合に共通の周期](counts/GssPeriod.md)（A、S 候補）。二進の任意の多重度、非有界な場合も含めて包含と一致は PSPACE 完全。[局所増加と剰余の照合](counts/check_gss_period.py)。

* [長さ四以上、または全て正の三の倍数の細分](counter/Subdivide.md)（B）。任意の連結ループなし多重グラフから作っても全指定根で $5d\le n-1$。[有限表の閉性](counter/check_subdivide.cpp)と[元の操作での検査](counter/check_subdivide_small.py)。

* [一出力点での到達集合の包含は coNEXP 完全](counts/Progressions.md)（A、S 候補）。多項式空間で条件を与えた等差数列の和集合を一本の軸上に実現する。各手の取り出し合計は二個まででよい。[軸上の到達と合同式の照合](counts/check_progressions.py)。

* [単独除去を禁じた場合と指定二穴](matching/Kernel.md)（B）。$2(m^--\tau)\le2\tau-\nu$ に一を加える必要があり得る根は最大の差を与える独立集合に共通の葉だけである。

* [成分ごとに入口を一点にできる場合](matching/Component.md)（B）。分数マッチングで分けた成分で外部の一穴評価と対不等式を使い、指定された範囲の根で $4d+1\le n$。

* [出力数の積に対する最良の共通周期](counter/Period.md)（A）。一入力点・一出力点では出力数の列ごとに最小周期の最大値を決定できる。[閉路からの経路と等号の検査](counter/check_period.py)。

* [元点間に任意の辺を追加できる細分](counter/Overlay.md)（B）。長さ三の倍数の道で元点がつながれば、長さ二を除く他の道と辺の追加で独立数が変わっても $5d\le n-1$。

* [倍と半分の手で全ての容量が二でも PSPACE 完全](counts/DyadicCapacity.md)（A）。指定回数をそろえる操作と容量を両立できる。[全手の再生](counts/check_dyadic_capacity.py)。

* [強連結な非有界系の格子](counter/Lattice.md)（A）。大きな座標が一つでもあれば格子条件が十分。最小周期は商群の指数で、有限個を除いた包含判定も可能。

* [一出力点系の一致](counts/Equality.md)（A、包含と合わせて S 候補）。増加列の一手を後回しにして、最小反例を縮める。追加した手に零検査を許すと閉性判定は coNEXP 完全。

* [両端から増やせる成分と線形桁の上界](verification/Frontiers.md)（A）。gss-PN で途中の各座標と周期の閾値を直接評価した。最小共通周期とその最初の閾値も多項式空間で求まる。

* [二つの任意の指定穴](matching/TwoHoles.md)（B）。通常手だけで $2f_{xy}\ge\alpha-2$ を保証する。

* [任意の二穴で一穴と同じ下界](verification/Two.md)（A）。偶数の独立数で残っていた一駒の差を埋めた。穴が隣接しなくても $2 f_{xy}\ge\alpha-1$。

* [任意個の指定穴](verification/Many.md)（A）。$k\ge2$ 穴から $2 f_X\ge\alpha-k+1$ で、各 $k$ について定数は最良。

* [各成分で一辺までの入口](matching/Adjacent.md)（B）。$2d\le2\nu^*-\tau$。単独除去を禁じたときの補正は $T$ に属する葉根だけ。

* [連結な三点までの入口](matching/Three.md)（B）。中点が入口でも四倍評価が成り立つ。D 禁止では根が三点内にある場合にも補正が残る。

* [長さ三以上を任意に混ぜる細分](counter/Mixed.md)（A）。ループなし多重グラフの各辺に二点以上を入れれば全根で $5d\le n-1$。選んだ木成分内なら二辺の道も使える。

* [有限のホーム集合に戻れる条件](counts/GssHome.md)（A）。gss-PN での存在条件をグラフで与え、存在、可逆性、活性を PSPACE 完全とした。

* [倍と半分の手で初期一個からの可逆性](verification/Return.md)（A）。全点が非有界でも可逆性、停止状態の存在、活性は PSPACE 完全。

* [半線形ホーム集合](counts/GcfHome.md)（A、S 候補）。入力点または出力点の制限で PSPACE 完全、片側の総数一までなら指定集合は $\Pi_2^{\mathrm P}$ 完全。明示された半線形の始点、戻り先を許す。

* [二穴の占有部分](verification/Occupied.md)と[三穴以上への拡張](counts/OccupiedMany.md)（A）。$|X|\ge2$ なら $2f_X\ge\alpha(G-X)$。一穴では破れ、各穴数での等号例もある。

* [指定した辺の三欄への加点](matching/Leaves.md)（B）。近傍の小さい独立集合を使って二欄ずつの和を強め、下界 $11/3$ への接近の必要条件を得た。

* [指定穴での最良性](counter/Sharp.md)（A）。穴数と占有部分の独立数を別々に指定しても、最大次数三以下の木で半分を切り上げた値が最良。占有部分も連結な等号例がある。

* [二つの終局の和集合](matching/Union.md)（B）。木の指定辺の三欄のどの二つからでも、重複を除いて独立数以上に届く。五点道の距離三では破れる。二複製での最大化集合とその近傍を除いて森となる盤では、近傍に掛ける係数を最良の 2 に下げられる。

* [独立な群の個々の終点を指定する条件](matching/Lift.md)（B）。個数の変化が合法な語では、指定した所属点を実現できるかどうかが操作の回数で決まる。完全二部グラフでは任意の占有集合間で跳び越す側の列を数えられる。

* [補グラフが非連結な場合](matching/Join.md)（B）。全ての指定根で $m\le\tau$。D 禁止で $m^->\tau$ になるには根が葉で被覆数が偶数である必要がある。五点から例がある。任意の途中配置で指定した占有独立集合を一点の損失以内で残せる。

* [D 禁止で被覆数を超える場合の完全な分類](matching/Join.md)（B）。補グラフが非連結なら、葉根とその隣を除いて星の非交和となり、辺を持つ星が奇数個で、残りが二点一辺だけではない場合に限る。

* [四点の道の両端での得点和](matching/Four.md)（B）。入口と出口が距離三でも、成分の独立数が奇数なら追加の得点条件が要らない。偶数では入口側の三穴に下界を仮定する。

* [四点の道の三穴条件を破る七点の木](matching/Four.md)（B）。この最小例には分数完全マッチングがない。

* [三穴条件を破る切断点と独立数四の全分類](matching/Four.md#5三穴条件を破る切断点と独立数四の全分類)（B）。独立数四の違反は七点の四種類だけである。分数完全マッチングがあれば違反には独立数六以上、十二点以上が要る。[逆向きの検算](matching/check_four_dual.py)。

次は、[分数マッチング数による得点和](Review.md#5次に確かめる一つの不等式)を、連結な三点までに入口を限らず示せるかを調べる。まず四点以上の入口が要る残余成分で、初手を変えた二通りの穴集合を比較する。

回数の選び方からは、全ての極小一流入集合に個別に代表があるところまで課した最適値が、同時に選べることを課した最適値より小さくなり得るか。木では根の隣点同士が隣接しないので差はない。

評価は今回の研究内での暫定評価。手証明・検算は AI による。初出、人による査読、全体の Lean 形式化は未確認。各項目に再現手順と検証範囲を記した。
