# 問題02　固定した二山と加法的周期性の先行研究

原問 A8 は、四山から通常の Nim の手を指し、正の山が一つになった時点で終了する。Nowakowski の2025年版は Brouwer と Guy による独立の部分解析を記し、4山が全て相異なり全て2より大きい場合を未解決範囲に挙げる。A8 の段落には両者の解析の書誌や個別の列の式は載っていない。今回参照した一次資料からは頭 $(3,4)$ と $(2,5)$ の具体的な列に関する優先権を確定できなかった。[原問 A8](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=9)

## 固定した二山の帰納

各 $a,b>0$ に対して $(a,b,c,d)$ が必敗となる唯一の $d$ を $f_{a,b}(c)$ と書く。既に得られている補完定理と mex の特徴付けから、$c$ における禁止集合は、それまでの列値 $\{f_{a,b}(t):t<c\}$ と次の $Y_c$ の和集合になる。[補完定理](../../research-round-4/gale/RowExistence.lean)・[合法手による mex の特徴付け](../../research-round-3/gale/completion/SparseCompletion.lean)

$$
Y_c=\{f_{i,b}(c):0\le i<a\}\ \cup\ \{f_{a,j}(c):0\le j<b\}.
$$

片方の固定山が0でもう片方が $b>0$ なら、$f_{0,b}(0)=0$、$c>0$ なら $f_{0,b}(c)=1+((b-1)\mathbin{\mathrm{xor}}(c-1))$。従って $b-1$ より大きい2冪を周期に選べる。$a+b$ の帰納法で、$Y_c$ を作る全ての列はやがて加法的周期列となり、周期の公倍数 $p$ を取れば $Y_{c+p}=Y_c+p$。

この形の mex の出力に対する定理は既に一般に証明されている。Jens Askgaard の定義2は、有限個の相異なる初期値の後で、既出値と有限集合 $Y_c$ の和から mex を作る列を扱う。定理1により、$Y_c$ がやがて加法的周期性をもてば、出力もやがて加法的周期性をもつ。従ってここでの応用は、Gale の合法手をこの再帰に帰着することにある。一般定理の先行研究には Dress–Flammenkamp–Pink (1999) と Landman の有限状態による証明 (2002) がある。[Askgaard, 定義2・定理1](https://math.colgate.edu/~integers/vg3/vg3.pdf#page=2)・[Dress–Flammenkamp–Pink](https://doi.org/10.1006/aama.1998.0632)・[Landman, §3](https://library.slmath.org/books/Book42/files/landman.pdf#page=3)

Garrabrant–Friedman–Landsberg は、三山の通常 Nim から有限個の局面への手を除く CIS-Nim について、山を一つ固定すると必敗対がやがて対角平行移動で繰り返すと Claim 5.5 に記している。そこではこの主張の証明を省いている。Gale の終局変更は無限個の局面に及ぶので、CIS-Nim の主張を直接適用することには追加の議論が要る。[CIS-Nim, Claim 5.5](https://arxiv.org/pdf/1201.0405#page=7)

## 二つの具体例の照合

各合法手で一山を任意のより小さな値にし、残りが高々一山なら必敗とする独立な再帰を実行した。$0\le c\le d\le96$ の各4,753対について、頭 $(2,5)$ の必敗対は47個、頭 $(3,4)$ では48個。全9,506対が報告された有限表と周期式に一致した。再帰で評価した異なる四山局面は75,815個。この有限照合と、任意の $c$ への等状態の反復証明を別々に再現できる。[合法手での照合](review_rows.py)・[周期証書の生成器](fixed_heads.py)・[頭 (2,5) の証書](row25.log)・[頭 (3,4) の証書](row34.log)

~~~sh
python3 -B research-round-16/gale/review_rows.py
~~~
