# 第33巡の追試

2026年12月30日。[研究索引](README.md)。各報告の末尾に単独での実行法と出力の読み方がある。以下では一般の下界、有限盤の探索、価格差、文法長の追試を区別する。

## 1　主要な数表の照合

[実行前の確認](../SECURITY.md#追試を始める前に)の上で、リポジトリ全体を用いる。確認環境は Python 3.12.16 の標準ライブラリ、Apple Clang 21 の C++20、[Lean 4.37.0-rc1](../lean/edge-loss/lean-toolchain) とビルド済みの依存先。アサーションを有効にする。リポジトリ直下で次を実行する。

~~~sh
python3.12 -B research-round-33/verify.py
~~~

[照合器](verify.py)は引数なしで次の四群を順に実行する。群名を空白区切りで指定すれば、その部分だけを実行する。本文中のコマンドは実行せず、固定した検算器の標準出力を行ごとに照合する。全群で一致すれば末尾は次の一行となる。

~~~text
OK board price grammar lean
~~~

|群|照合する範囲|
|---|---|
|board|[中央からの入口](pairs/Center.md)の最初の四行、[三穴](branches/Triple.md)、[多穴](branches/Transport.md)、[接点の境界](branches/ShortPorts.md)、[五倍評価](counter/Short.md)の最初の十二行と第3節の集計|
|price|[二本の木の局所費用](counts/Gap.md)、[接続](pairs/Network.md)、[カット式](counts/PriceCut.md)、[葉と普遍頂点](pairs/Hub.md)|
|grammar|[連結部分の下界](grammar/Blocks.md)、[一般構成](counts/General.md)、[二値化](counts/PrimeCycle.md)、[一つの比](counts/Ratio.md)、[二つの比](counts/Joint.md)、[多項式](counts/Factor.md)、[一次](counts/Delta.md)、[文字数を制限した場合](counts/Alphabet.md)|
|lean|[余る奇成分](pairs/Barrier.lean)、[極限比](pairs/Near.lean)、[中央からの入口](pairs/Center.lean)の順に、二、二、三定理の依存公理|

これは主要な十七表の全部または一部と Lean 三ファイルの照合である。他の検査や大きい盤の再探索は含めていない。

## 2　一般評価と計算の役割

[一般下界](pairs/Center.md)のうち、分解の存在、向きの制限、途中で数えた駒を失わない終点の処理は紙上の議論である。[検算器](pairs/check_center.py)は[前段の生成器](pairs/check_barrier.py)を通じて第31・32巡の表と規則を読み、一時ディレクトリに C++ を生成し、コンパイル・実行する。最後の二行は

~~~text
all productions verified (excluding singleton): 37974
root productions 11875, without pair bound 0
~~~

である。残した表の全ての許された組について、生成した下界を同じ型のより弱い表で覆えること、全体の根で二手順の和が基準を満たすことを調べる。基底からの帰納が任意の点数を扱う根拠である。[別の小盤検査](pairs/check_center_small.py)は元の跳躍から残数を求める。こちらは最大二十六点の例を含み、照合器からは外した。

Lean の三ファイルでは公理はそれぞれ propext、Classical.choice、Quot.sound のみ。Center.scores には二局の実現性、補修と得点和を、Center.bound には得点からの不等式や旧評価を仮定として与える。グラフからの導出や有限表の正しさの形式化は含まない。

[三穴](branches/Triple.md)と[多穴](branches/Transport.md)は手証明である。二つの検算器は木の列挙を共有する。移動補題で仮定する違反自体が出なかった場合、含意の前提を満たす例での動作は検査できていない。[十四点の別探索](counter/Fourteen.md)は独立な六点とマッチングを固定した検査である。

## 3　二十一点までの五倍評価

[全件の再現コマンドと分割ログ](counter/Short.md#4小盤の独立検算と実行法)を参照。十五点以下は[以前の検査](../lean/edge-loss/FifteenAll.md)、十六点と二十点は一般不等式を使う。十七、十八、十九、二十一点では独立数を絞り、深さ優先探索木と追加辺の区間で全入力を覆う。初手 D または U の後は O だけで済む手順を探すため、成功すれば元の最少費用の上界となる。失敗しても元の最少費用の下界にはならない。

照合器の board は六点までの全手を許す最短路、七点までの木の区間、母関数による根付き木の総数を計算する。続いて既存の C++ の表の全行を読み、各剰余類の担当数と総数を照合する。特に次は点数、根付き木数、区間数、状態の延べ数の**記録の集計**である。

~~~text
recorded 19 4688676 5911556 19298150549
recorded 21 35221832 36503832 67798689491
~~~

第33巡では C++ の全分割を実行した。別担当が同じ検査器で十七点、十九点の分割 3、二十一点の分割 0 も確認した。大きい盤全件の別実装による追試はしていない。

## 4　価格と圧縮

- 価格差の上界は[六手の全検査](counts/Seventh.md)に依存する。下界の局所費用は [Gap](counts/Gap.md) の二十二点で、倍にした費用の最小値が 14 と 15、二出力だけを数えると 6 と 6。別の骨格サイズについては[葉を同一視した検査と達成列](counter/Price.md)を使う。これらを全予算に延ばす整数の配分は本文の証明による。
- [重み付きマークグラフ](counts/General.md)では三角形の活性 928 件、回数自由 16,064 件、回数指定 25,056 件と、多重グラフの回数指定 720 件を直接探索と比較した。長大な列は展開せず、文法の接頭収支を検査する。任意の成功列についての下界は[射影と窓の議論](grammar/Blocks.md)による。
- [一次の部分語数](counts/Delta.md)と[多項式の場合](counts/Factor.md)は分割の実装を共有する。[文字数の制限](counts/Alphabet.md)では符号の復号や周期区間も検査する。有限語での照合は、最小文法の探索、確率的な上界の証明、先行研究の網羅調査を兼ねない。

検算と相互点検は AI による。人による査読は未了である。

## 5　被覆数だけで抑える案の最小反例

[指定根の定義](pairs/Center.md#1主張)で $3d\le\tau+1$ を検討する。$n\ge2$ の全連結盤で、この式を破る最小点数は **十一** である。

実際、十点以下では[十五点までの五倍評価と等号分類](../lean/edge-loss/FifteenAll.md)により $d\le1$。十点では $d=2$ が等号になり、分類にその例がない。$\tau=1$ なら盤は星で、どの根からでも U 一手で中心を空けて独立にでき、$d=0$。従って $d=1$ なら $\tau\ge2$ で、$3d\le\tau+1$。$d\le0$ は明らかである。

一方、[既報の木の構成](../research-round-32/matching/CoverTree.md#3偶数の被覆数を持つ木)の $T_3$ を使う。根 $0$ と点 $1$ を結び、$1$ から長さ三の道を三本、互いに内部が交わらないように出す。道上の新しい点を順に $(2,3,4),(5,6,7),(8,9,10)$ とする。$\{1,3,6,9\}$ が被覆で、互いに素な辺 $01,23,56,89$ があるので $\tau=4$。既報では $m=6$ であり、下の直接検査でも同じ値を得る。従って $3d=6>5=\tau+1$ だが、$5d=10<11$ である。

[全操作の 0–1 最短路](counter/check_short_small.py)で満杯から全ての独立配置までの距離の最小値を取る。さらに U で $0,1$ を空け、五回の O を行う達成列を再生する。リポジトリ直下から Python 3.12 で実行する。上の一括照合とは別の入力である。

~~~sh
(cd research-round-33/counter && python3.12 -B - <<'PY'
from check_short_small import independent, distances
edges = [(0, 1)]
for i in [2, 5, 8]:
    edges.extend([(1, i), (i, i+1), (i+1, i+2)])
masks = {(1 << i) | (1 << j) for i, j in edges}
ends = independent(11, masks)
dist = distances(11, masks, True)
alpha = max(p.bit_count() for p in ends)
m = min(dist[p] for p in ends)
print(alpha, 11-alpha, m, m+alpha-11)
p = (1 << 11) - 1 - 3
for i, j, k in [(3,2,1), (5,1,0), (9,8,1), (7,6,5), (0,1,2)]:
    a, b, c = 1 << i, 1 << j, 1 << k
    assert a | b in masks and b | c in masks and i != k
    assert p & a and p & b and not p & c
    p ^= a | b | c
assert p in ends and dist[p] == m == 6
print([i for i in range(11) if p >> i & 1])
PY
)
~~~

期待出力は順に $\alpha,\tau,m,d$ と、示した手順の終局である。

~~~text
7 4 6 2
[2, 4, 5, 10]
~~~

木の値は第32巡の既報である。ここでの追加は最小点数の確認と達成列の直接照合で、十点以下の除外は既存の有限検査に依存する。
