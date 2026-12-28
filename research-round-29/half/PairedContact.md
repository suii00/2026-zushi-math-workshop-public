# 問題13　対の上界の等号なら、根の次の全接点が必須である

2026年12月28日。[対の不等式による分解](PairedCut.md)の続き。[ずしフェス問題13](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/)の根付きの派生問題を扱う。ここでは接点の切断を調べる。閉路階数の上限は設けない。

## 1　結論と外部定理の範囲

[前稿](PairedCut.md)と同じく、有限単純無向連結グラフ $G$ で、満杯から独立配置まで、通常跳躍および根 $y$ の D, U, L を有料、C を無料とする。最少手数を $m$、独立数を $\alpha$、超過を $d=m+\alpha-|G|$ とする。$f_S$ は指定された初期穴 $S$ から通常手だけで得られる最大終局駒数である。

**定理。** $|G|\ge3$ とし、葉 $y$ と隣点 $x$ に対して $H=G-\{y,x\}$、$T=N_G(x)\cap V(H)$ とする。$\alpha$ が奇数 $2h+1$ のとき、次の仮定だけを置く。
$$
                   f_y(G)\le h+1,\qquad f_{yx}(G)\le h .            \tag{0}
$$
このとき以下が成り立つ。

* $H$ は二点以上の連結グラフで、$\alpha(H)=2h$ である。

* $y$ は $G$ で必須である。
* $T$ の各点 $a$ は $H$ で必須であり、$E=H-a$ は連結である。特に $T$ は独立である。
* $b$ を $a$ の $H$ 内の任意の隣点とする。$T=\{a\}$ なら $f_b(E)=h-1$。$|T|\ge2$ なら、どの $t\in T-\{a\}$ に対しても $f_b(E)=h,\ f_{bt}(E)=h-1$。

(0) は通常手の一穴、二穴に関する仮定であり、次に使う (P) により両方とも等号を意味する。前稿で $2d=\alpha-1$ なら $y$ は葉で (0) が成り立つと分かったので、 **三点以上で必須でない根では $2d\le\alpha-2$** である。逆に (0) から根付き手数の等号を仮定してはならない。五点の四角形と葉の例では $H$ は三点道、$T$ は両端、$E$ は辺である。

以下で使う通常手の入力は @avigshragai の公開 Lean 証明による。[追試記録](../../lean/solitaire-half-audit/README.md)と[五結論の取り出し](../paired/Transfer.lean)の `Transfer29.bundle` を参照。公開版の [all_producers](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Results/Main.lean) を [bundle_of_producers](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Induction/Assemble.lean) に入れると、[Bundle の五つの結論](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Induction/Contracts.lean)を使える。二点以上の連結盤 $K$、相異なる二点 $u,v$ について
$$
 f_u(K)+f_{uv}(K)\ge\alpha(K),\qquad 2 f_u(K)\ge\alpha(K)-1 .       \tag{P,R}
$$
さらに第4節の一か所で同じ Bundle の BranchBound を使う。二成分、三成分の同時起動も公開版の手順であり、以下に使う形を示す。

## 2　空点を共有して成分を処理する

まず $H$ が連結のときの記法を準備する。接点 $a$ を取り、$H-a$ の二点以上の成分を $E_1,\ldots,E_r$、一点成分数を $\ell$ とする。$\delta=\alpha(H)-\alpha(H-a)$、$\alpha_i=\alpha(E_i)$ と置く。従って $2h=\delta+\ell+\sum\alpha_i$。$E_i$ で $a$ の隣点 $b_i$ と、その隣点 $c_i$ を任意に選び、
$$
 u_i=f_{b_i}(E_i),\quad v_i=f_{c_i}(E_i),\quad w_i=f_{b_i c_i}(E_i)
$$
とする。三つのうちどの二つの和も $\alpha_i$ 以上である。$u_i+v_i$ については、二点の盤なら直接分かる。三点以上なら辺 $b_i c_i$ の一端、例えば $b_i$ に他の隣点 $z$ がある。穴 $c_i$ へ $(z,b_i,c_i)$ と跳び、(P) を $b_i,z$ に適用する。もう一端の場合は逆である。

$a$ だけが空、二つの成分 $E_i,E_j$ は満杯とする。$(c_i,b_i,a),(b_j,a,b_i)$ で $a$ を再び空にし、得点 $v_i+u_j$ を実現できる。順序を入れ替えた場合と合わせ、両成分の独立数の和の半分以上が残る。三成分なら、二手目の後で $E_i,E_j$ の内部手順に入る前に $(c_k,b_k,a),(b_i,a,b_k)$ と跳ぶ。$w_i+u_j+v_k$ が残る。巡回した $w_j+u_k+v_i$ との和が三成分の独立数の和以上なので、よい方を選ぶ。従って **二点以上の成分がちょうど一個でなければ**、二個、三個ずつの組に分け、$a$ を空に戻しながら、独立数の和の半分以上を残せる。一点成分は満杯で残す。[公開版の二成分](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Openings/Pair.lean)と[三成分](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Openings/Triple.lean)の手順である。

**$H$ の連結性。** 葉の隣点 $x$ を含む最大独立集合なら $x$ を $y$ に交換できるので $\alpha(H)=2h$ である。ここではまだ $H$ を連結と仮定せず、上の二成分、三成分の手順を共有点 $a$ の代わりに $x$ で使う。$H$ の二点以上の成分を $K_i$、その個数を $q$、一点成分数を $l$ とし、各 $K_i$ の接点 $a_i$ と隣点 $b_i$ を選ぶ。得点を $U_i=f_{a_i}(K_i),\ V_i=f_{b_i}(K_i),\ W_i=f_{a_i b_i}(K_i)$ と書く。以下で別に $l$ 駒を残す。

* $q=0$ なら $f_{yx}(G)=2h>h$。
* $q=1$ なら一穴 $y$ から $(a_1,x,y)$ と跳び $1+l+U_1$ を得る。二穴 $y,x$ から $(b_1,a_1,x)$ と跳べば $l+W_1$ 以上を得る。実際、$x$ と衝突する駒があればその点から $x$ を越えて $y$ へ跳び、なければ $x$ の駒も残せる。(0) と (P) により $2h\ge2l+U_1+W_1\ge2h+l$。よって $l=0$ である。
* $q\ge2$ が偶数なら、二穴 $y,x$ から $(b_i,a_i,x),(a_j,x,y)$ と跳び、$y$ の一駒と $W_i+U_j$ を得る。$i,j$ の交換により二成分の独立数の和の半分以上を取れる。残りは $x$ を共有して二成分ずつ処理すれば $f_{yx}(G)\ge1+h$ となる。
* $q\ge3$ が奇数なら三成分 $K_i,K_j,K_k$ を取り、他は二成分ずつ組にして独立数の和の半分以上を取る。三成分は次のように使う。一穴 $y$ から $(a_i,x,y)$ と跳び、他の二成分を $x$ で組にすると、$1+U_i+U_j+V_k$ を得る。二穴 $y,x$ から
$$
    (b_i,a_i,x),\quad(a_j,x,a_i),\quad(b_k,a_k,x),\quad(a_i,x,y)
$$
  と跳ぶと $1+W_i+U_j+W_k$ を得る。両手順は $x$ が空で終わる。(0) により $S=\sum_{v=i,j,k}\alpha(K_v)$ として
$$
      U_i+U_j+V_k\le S/2,\qquad W_i+U_j+W_k\le S/2-1.
$$
  二式を足して $U_i+W_i\ge\alpha(K_i),\ V_k+W_k\ge\alpha(K_k)$ を使うと $2U_j\le\alpha(K_j)-1$ である。これは三成分のどの順でもよい。よって $W_j\ge U_j+1$ かつ $U_j+W_j\ge\alpha(K_j)$。第二式を巡回して足すと、左辺 $\sum(2W_j+U_j)$ は $3S/2$ より大きく、矛盾である。

従って $H$ は二点以上で連結である。$q=1$ の両得点で、任意の接点 $a$ と $H$ 内の隣点 $b$ に対し $f_a(H),f_{ab}(H)$ はともに $h$ 以下、よって (P) からともに $h$ である。さらに二穴 $y,x$ から $(b,a,x),(t,x,y)$ と跳んで $y$ の一駒を残せる。まとめると
$$
                f_a(H)=f_{ab}(H)=h,\qquad
 f_{abt}(H)\le h-1\quad(t\in T-\{a,b\}) .                         \tag{1}
$$
以後は再び $H-a$ の成分 $E_i$ を使う。二穴 $y,x$ から通常手で最後に $x,y$ のうちちょうど一方が占有された独立配置を作る。$H$ の残数を $p$ とすれば (0) により
$$
                        p\le h-1 .                                  \tag{2}
$$
最後に $x$ が $H$ と衝突する可能性があるときは、衝突する一点から $x$ を越えて $y$ に跳べばよい。この一手を許すと $H$ で修正前に残せる数の上限は $p\le h$ である。

## 3　三成分以外の切断を除く

$r=0$ なら $H$ は星で $f_a(H)=\alpha(H)$ となり (1) に反する。

$r=1,\ell\ge1$ とする。$a$ に葉があるので $\delta=0$ である。$f_{ab_1}(H)\ge\ell+u_1$ により $w_1\ge\alpha_1-u_1\ge h$。一点成分 $z$ を一つ選び、二穴 $y,x$ から
$$
                  (z,a,x),\quad(c_1,b_1,a),\quad(a,x,y)
$$
と跳ぶ。$x,a$ は空、$E_1$ では $b_1,c_1$ が空である。$p=\ell-1+w_1\ge h$ が得られ (2) に反する。

$r\ge2,\ r\ne3$ のとき、二成分を選び、二穴 $y,x$ から
$$
                  (b_i,a,x),\quad(c_j,b_j,a),\quad(a,x,y)             \tag{3}
$$
と跳ぶ。$x,a$ は空であり、二成分から $u_i+w_j$ が得られる。順序を替えた $u_j+w_i$ との比較で、独立数の和の半分以上が残る。残りの $r-2$ 成分には第2節を使える。従って $2p\ge2h-\delta+\ell\ge2h-1$ となり、整数性で (2) に反する。

## 4　三成分の場合

$r=3$ とし、$X_i=2u_i-\alpha_i,\ Y_i=2v_i-\alpha_i,\ Z_i=2w_i-\alpha_i$ とする。同じ添字ではどの二つの和も非負である。$i,j,k$ は $1,2,3$ の任意の順列とする。二穴 $y,x$ から $(b_i,a,x)$ の後で次の二通りを使う。

* 第2節の二成分の手順で $u_i+u_j+v_k$ を得る。
* $(c_j,b_j,a),(x,a,b_j),(c_k,b_k,a),(b_j,a,x)$ と跳ぶと、$a$ が空で、各成分の穴は順に $b_i$、$b_j,c_j$、$b_k,c_k$ となる。従って $u_i+w_j+w_k$ を得る。

いずれも別に $\ell$ 駒を残し、$x$ 占有、$y,a$ が空である。よって
$$
 X_i+X_j+Y_k\le D,\qquad X_i+Z_j+Z_k\le D,\qquad D=\delta-\ell .    \tag{4}
$$
$T=\{a\}$ のときは最後の修正が不要であるから、両式の右辺を $D-2$ にできる。このとき両式を足すと $X_j+Z_j,Y_k+Z_k\ge0$ より全ての $X_i\le D-2\le-1$。すると $Z_i\ge-X_i$ より、第二式の左辺を巡回して足した和 $\sum_i(X_i+2Z_i)$ は正となる。右辺は負であり、単独接点はない。

第一式を $j,k$ を交換したものと足すと、全ての $X_i\le D$ である。一点成分があれば $\delta=0$ で $D<0$ となるが、第二式を巡回して足せば先ほどと同じ矛盾になる。従って $\ell=0$。

**他の接点 $t$ は、その属する $E_i$ における $a$ の唯一の隣点である。** そうでなければ $b_i\ne t$ と選べる。$H$ の穴 $a,b_i,t$ から $E_i$ で $f_{b_i t}(E_i)$、他の二成分で第2節の半分を得る。(1) と (P) より
$$
 h-1\ \ge\ \alpha_i-u_i+(\alpha_j+\alpha_k)/2,\qquad
             2-\delta\le X_i\le\delta .
$$
よって $\delta=1,\ X_i=1$。(4) から $X_j+Y_k,X_k+Y_j,Z_j+Z_k$ は全て非正。前二つの和は非負なので $X_j=X_k=-Y_j=-Y_k$。さらに $Z_j\ge|X_j|,Z_k\ge|X_k|$ だから $X_j=Y_j=Z_j=0$ であり、これは $c_j$ の全ての選び方について成り立つ。

$a$ が必須なので、$a$ を含む $H$ の最大独立集合の $E_j$ への制限は、$b_j$ を避けた最大独立集合である。ここで公開版 [BranchBound](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Induction/Contracts.lean) を $E_j$ の必須でない点 $b_j$ と、その外の隣点 $a$ に使う。三択のうち

* ある隣点 $c_j$ で $u_j+v_j\ge\alpha_j+1$ は不可能。
* $E_j-b_j$ が連結で、ある隣点 $c_j$ について $2f_{c_j}(E_j-b_j)>\alpha_j$ も不可能。$b_j$ を空のままにすると $w_j\ge f_{c_j}(E_j-b_j)$ だからである。

残る結論は [Return](https://github.com/avigshragai/fools-solitaire-lean/blob/944a5b489ec923bffc78b57ec8b39298c44d12b5/LeanPractice/FoolsSolitaire/Branch/Return.lean) である。すなわち $E_j$ と $a$ の誘導部分で、$a$ だけが空の状態から通常手で $a,b_j$ が空、$E_j$ 内は独立で $\alpha_j/2$ 駒以上の状態にできる。他の二成分に (3) をよい順に行ってからこの手順を使うと、$x,a$ は空、$y$ は占有で $2p\ge2h-1$ となり、(2) に反する。これで太字の主張が従う。

従って $a,t$ は橋で結ばれ、$t$ も切断点である。既に示した条件を今度は $t$ に適用すれば、$H-t$ も二点以上の三成分だけからなる。さらに $a$ と異なる第三の接点は $H-t$ の $a$ 側にしか置けず、太字の主張を $t$ 側から使うとそこにも置けない。よって $T=\{a,t\}$。二穴 $y,x$ から $(t,a,x)$ と跳び、$a,t$ に残った二成分ずつを第2節で処理する。$a,t$ がともに空なので $x$ の駒を残せる。$a,t$ は隣接しており、除いた後の独立数は $2h-1$ 以上だから、再び (2) に反する。これで全ての切断点を除いた。

## 5　残る連結成分

任意の接点 $a$ について $E=H-a$ は連結で、$H$ は独立数二以上の連結盤なので $|E|\ge2$。$T=\{a\}$ のとき、二穴 $y,x$ から $(b,a,x)$ の後で $E$ を一穴から解けば $x$ の駒を残せる。よって (2) と (R) により
$$
                  2h-\delta-1\le 2f_b(E)\le2h-2 .
$$
従って $\delta=1$ で $f_b(E)=h-1$。

$|T|\ge2$ とする。$b\ne t$ となる $a$ の隣点 $b$ と別の接点 $t$ が必ず取れる。取れない場合、$a$ の唯一の隣点がもう一つの接点であり、その接点が切断点になってしまう。$a$ を空に保てるので (1) と (P) より
$$
 2h-\delta\le f_b(E)+f_{bt}(E)\le h+(h-1) .
$$
従ってどの接点も必須である。接点同士は隣接できないから、上の式で $b,t$ は任意に選べ、各得点の等号も従う。

最後に $G-y$ の独立集合が $x$ を含めば、$H$ で必須の接点を少なくとも一つ避ける。従って $\alpha(G-y)=2h$ であり、$y$ も必須である。

## 6　追試と限界

[検算器](check_paired_contact.py)をリポジトリの直下で実行する。

~~~sh
python3.12 -B research-round-29/half/check_paired_contact.py
~~~

Python 3.12 の標準ライブラリと [同型判定](../../lean/edge-loss/check_rank_three_small.py)を使用した。$H$ は孤立点や複数成分を許し、一〜六点の全 208 同型類で、接点を非空部分集合の全てから選び $G$ が連結な 9,260 通りを調べた。同じ $H$ の接点の選び方は自己同型でまとめていない。うち 1,445 通りで $H$ が非連結。$\alpha$ が奇数の 4,047 通りで、初期穴 $y$ と $y,x$ から通常跳躍を直接試した。(0) を満たすのは三点道の両端を接点とする一通りであった。

第4節の二通りの開き方については、辺、三点道の二つの根、三角形、四角形から重複を許して三成分を選び、共有点と根を加えた盤でも追試した。追加接点なし、第一成分の指定点、同成分のその隣点、の三設定で、成分の順序を変えた計 630 件の得点下界を確かめた。これは (4) を仮定 (0) なしで比較できるよう、$h$ の代わりに実際の二穴の最大得点を用いた検査である。

定理は第1節の外部結果を使う一般証明であり、有限検査はその一部の点検である。今回の等号の分類は Lean 未形式化。五点を超える例は[続稿の一般証明](TwinEnd.md)で除いた。初出は未確認。AI による導出と検算で、人による査読は未了。
