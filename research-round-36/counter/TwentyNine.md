# 問題13　二十九点の候補と分数完全マッチングがある場合の部分検査

2027年1月2日。[最初の穴を選べる原問](https://dwest.web.illinois.edu/regs/foolsol.html)から派生した[指定根の費用](../../lean/edge-loss/Slope.md)を調べる。有限単純無向連結グラフの一点 $x$ を指定し、満杯から独立配置を目指す。相異なる三点の道での $110\to001$（両端の隣接可）、根の単独除去、隣駒と根の駒の同時除去、根から隣の穴への移動は各一手、根の穴への補給は無料とする。最少手数を $m$、点数を $n$、独立数を $\alpha$、最小被覆数を $\tau$、通常と分数の最大マッチング数を $\nu,\nu^*$、超過を $d=m-\tau$ とする。

## 1　分数完全マッチングと点数

$n\ge7$ とし、$r=2(\nu^*-\nu),\ p=\tau-\nu-r,\ u=n-2\nu-r$ と置く。[奇閉路と組の分解](../../research-round-35/cover/WhitePairs.md)より $r,p,u$ は非負整数である。[二例外の分類](../../research-round-29/half/TwinEnd.md)の $\alpha\ge2d+2$ と $\alpha=n-\tau$ から
$$
 n+u=2\alpha+r+2p\ \ge\ 4d+4+r+2p .
$$

**分数完全マッチングがあるとき**は $u=0$。従って $n\ge4d+4$ であり、$n=4d+4$ なら $p=r=0$ で完全マッチングがある。$n=4d+5$ なら $r$ が奇数なので
$$
  r=1,\quad p=0,\quad \alpha=\nu=2d+2,\quad \tau=2d+3 .
$$
このとき根とその任意の隣点の二穴から通常跳躍だけで独立に残せる最大数はちょうど $d+1$。実際、[二穴の下界](../../research-round-32/verification/Two.md)で $d+1$ 以上あり、$q$ 駒を残せれば同時除去を初手にして $m\le n-1-q$ より $q\le\alpha-1-d=d+1$ である。

## 2　二十九点での必要条件

$n=29$ で $5d>n$ なら[七点以上の定理](../../research-round-35/root/Three.md)で $d=6$。[被覆数の評価](../../research-round-35/cover/All.md)と $\alpha\ge14$ で $12\le\tau\le15$。[マッチング数十以下](../../research-round-35/counter/LowMatching.md)と、十一での[残部](../cover/Rest.md)、[細分木](../cover/Forest.md)、[特別な組](Trimmed.md)から $\nu\ge12$ である。$2\nu\le29$ より $\nu\le14$。

[二十八点と同じ不等式](Mixed.md#1範囲と候補)で $u=29-2\nu-r$ とすると、残る $(\tau,\nu,r)$ は次の十九通り。欄の数は $r$ の候補で、実現可能性は仮定しない。

|$\tau$|$\nu=12$|$\nu=13$|$\nu=14$|
|---:|---|---|---|
|12|0|なし|なし|
|13|0, 1|0|なし|
|14|0, 1, 2|0, 1|0|
|15|0, 1, 2, 3|0, 1, 2|0, 1|

$u=0$ は第1節で $(15,14,1)$ の一つに限られる。根とその任意の隣点を穴にしたとき、通常跳躍だけでの最大終駒数は七でなければならない。

## 3　最初の一区画

$(15,14,1)$ を[根付きの生成式と得点表](Mixed.md)で調べた。目標は $\alpha-5=9$。順序付きの式は 37,981,110,158,413 個、個別に戻しても不足する式は 500,739 個、同型をまとめた形は 178,857 個。[検査記録](partial29.txt)では**形の辞書順を零から数え、八で割った余りが零の 22,358 形**で、[組を選び直せる区間検査](Pairs.md#2必須辺を使って終点の組を選び直す)により全ての許される追加辺に対する手順が得られた。74,456 区間、1,525,771,765 訪問、最大分割深さ二。

残る 156,499 形は未検査である。余り一から七の七区画は各 22,357 形。一つの盤が複数の形で現れ得るため、検査済みの盤の割合は分からない。他の十八候補を含め、二十九点での五倍評価は未解決である。

## 4　検算と再開

Apple Clang 21、C++20、Python 3.12.16 を使用。アサーションを有効にし、リポジトリ直下から実行する。出力の各欄は[二十八点の記録](Mixed.md#6被覆数とマッチング数が等しい三通り)と同じ。

~~~sh
set -e
d=$(mktemp -d)
p=research-round-36/counter
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic -DBOARD_29 -DREMATCH \
  "$p/check.cpp" -o "$d/check"
"$d/check" 15 14 1 0 8 > "$d/part0"
diff -u "$p/partial29.txt" "$d/part0"
python3.12 -B - "$p" "$d/part0" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from count import candidates, count
cases = [c for c in candidates(29) if c[1] >= 12]
assert cases == [(a,b,r) for a in range(12,16) for b in range(12,min(a,14)+1)
                 for r in range(a-b+1)]
assert [c for c in cases if 2*c[1]+c[2] == 29] == [(15,14,1)]
h, line = Path(sys.argv[2]).read_text().splitlines()
head = list(map(int,h.split()))
assert head[:6] == [29,15,14,1,0,0]
assert head[9] == count(29, [(15,14,1)])[(15,14,1)]
a, b, done, *_ = line.split()
assert (a,b,line.split()[-1]) == ("0","8","verified")
assert int(done) == (head[-1]+7)//8
assert [len(range(i,head[-1],8)) for i in range(1,8)] == [22357]*7
print(len(cases), head[9], done, head[-1]-int(done))
PY
~~~

期待値は `19 37981110158413 22358 156499`。別計数は全生成式の個数を照合する。区間の手順の独立検査は行っていない。

既存の区画を保つには、最後の二引数を `1 8` から `7 8` に替えて一つずつ検査する。全区画が完了した場合だけ、番号順に二行ずつ連結して `python3.12 -B "$p/count.py" 29 15 14 1` の標準入力に渡せる。

別案として、各区画に入ってから[奇閉路の切り直し](../../research-round-35/counter/Cycles.md#5得点表切り直し追加辺)を先に試す余地がある。黒黒辺を戻し、別の一辺を外した木で手順を組み直す。黒黒辺を組には使わず、全黒占有の補修は全辺を戻してから行う。元の形番号を保ち、切り直しで成功した形と区間検査に回した形の合計を照合すれば、先に終えた区画との重複や漏れを避けられる。二十九点でのこの案は未実施である。

本稿は AI による計算と論証である。初出の確認、Lean 形式化、人による査読は未了である。
