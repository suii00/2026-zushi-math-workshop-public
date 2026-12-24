## 仕事1 − 全探索

指定の13例をすべて計算しました。最大の \((8,2)\) では、辺 \(ab\) を1本削除すると \(F_s\) は **33 から 28** に下がります。

| \((m,\ell)\) | \(F_s(G)\) | \(F_s(T)\) | 減少幅 | 訪問状態数 \(G\) | 訪問状態数 \(T\) |
|---|---:|---:|---:|---:|---:|
| \((1,2)\) | 5 | 5 | 0 | 138 | 47 |
| \((2,2)\) | 9 | 8 | 1 | 1,465 | 535 |
| \((3,2)\) | 13 | 11 | 2 | 9,181 | 3,448 |
| \((4,2)\) | 17 | 15 | 2 | 41,585 | 14,303 |
| \((2,3)\) | 13 | 12 | 1 | 2,163 | 606 |
| \((3,3)\) | 19 | 17 | 2 | 16,883 | 4,428 |
| \((2,1)\) | 5 | 5 | 0 | 496 | 271 |
| \((3,1)\) | 7 | 7 | 0 | 2,000 | 1,240 |
| \((5,2)\) | 21 | 18 | 3 | 151,234 | 48,156 |
| \((6,2)\) | 25 | 21 | 4 | 468,603 | 139,856 |
| \((7,2)\) | 29 | 25 | 4 | 1,283,985 | 362,404 |
| \((8,2)\) | 33 | 28 | 5 | 3,190,902 | 857,888 |
| 混合 \((2,3,2)\)／\((3,2,2)\) | 15 | 13 | 2 | 63,270 | 19,685 |

訪問状態数は対称性でまとめた後の数です。各枝は「根 \(u_i,w_j\) に駒があるか」と「葉に何枚駒があるか」で表し、同じ側で葉数が等しい枝だけを並べ替えて同一視しました。左右の交換は使っていません。この同一視はグラフの自己同型によるので、合法手も終局の駒数も保存されます。穴が1個の全初期状態から、合法手のない状態まで探索しました。必須の8例と混合例は、頂点ごとのビットマスクを使う**対称性なしの別実装**でも \(F_s\) がすべて一致しました。

以下が全探索に使った JavaScript です。各行の出力は `[ケース, [Fs(G), 訪問状態数G], [Fs(T), 訪問状態数T]]` で、上の表に対応します。

```javascript
const print = x => console.log(JSON.stringify(x));

function side(L) {
  L = L.slice().sort((a,b) => a-b);
  // 各枝を 2*k+r で表す。k は葉の駒数、r は根の占有ビット。
  const q = L.map(l => 2*(l+1)), m = L.length;
  const states = [], ids = new Map();

  function key(v) {
    let k = 0;
    for (let i=0; i<m;) {
      let j=i+1;
      while (j<m && L[j]===L[i]) j++;
      for (const t of v.slice(i,j).sort((a,b) => a-b)) k=k*q[i]+t;
      i=j;
    }
    return k;
  }

  function gen(v) {
    const i=v.length;
    if (i===m) { ids.set(key(v),states.length); states.push(v); return; }
    const lo=i && L[i]===L[i-1] ? v[i-1] : 0;
    for (let t=lo; t<q[i]; t++) gen([...v,t]);
  }
  gen([]);

  const id=v => ids.get(key(v));
  const full=q.map(t => t-1);
  function edit(v,i,x,j=-1,y=0) {
    const w=v.slice();
    w[i]=x;
    if (j>=0) w[j]=y;
    return id(w);
  }

  const holes=new Set();
  for (let i=0; i<m; i++) {
    holes.add(edit(full,i,full[i]-1)); // 根が穴
    holes.add(edit(full,i,full[i]-2)); // 葉が穴
  }

  const tab=states.map(v => {
    const local=[new Set(),new Set()], root=[new Set(),new Set()];
    const put=(h,h2,s) => local[h].add(2*s+h2);
    let count=0;
    for (let i=0; i<m; i++) {
      const r=v[i]&1, k=v[i]>>1;
      count+=k+r;
      root[r].add(edit(v,i,v[i]^1));
      if (!r) continue;
      if (k>0 && k<L[i]) for (let h=0; h<2; h++)
        put(h,h,edit(v,i,2*k));       // 葉 → 根 → 葉
      if (k>0) put(0,1,edit(v,i,2*(k-1)));    // 葉 → 根 → ハブ
      if (k<L[i]) put(1,0,edit(v,i,2*(k+1))); // ハブ → 根 → 葉
      for (let j=0; j<m; j++) if (!(v[j]&1))
        put(1,0,edit(v,i,v[i]-1,j,v[j]+1));  // 根 → ハブ → 根
    }
    return {local:local.map(s=>[...s]), root:root.map(s=>[...s]), count};
  });
  return {tab,full:id(full),holes:[...holes]};
}

function solve(A,B,ab) {
  // c の下位3ビットが a,b,d の占有状態。
  const D=B.tab.length, seen=new Uint8Array(8*A.tab.length*D);
  const stack=[];
  function add(a,b,c) {
    const id=8*(a*D+b)+c;
    if (!seen[id]) { seen[id]=1; stack.push(id); }
  }
  for (const c of [3,5,6]) add(A.full,B.full,c);
  for (const a of A.holes) add(a,B.full,7);
  for (const b of B.holes) add(A.full,b,7);

  const nbr=ab ? [[1,2],[0,2],[0,1]] : [[2],[2],[0,1]];
  const core=Array.from({length:8},(_,c) => {
    const out=[];
    for (let y=0; y<3; y++) for (const x of nbr[y]) for (const z of nbr[y])
      if (x!==z && (c&(1<<x)) && (c&(1<<y)) && !(c&(1<<z)))
        out.push(c^(1<<x)^(1<<y)^(1<<z));
    return out;
  });

  let count=0, best=0;
  while (stack.length) {
    const s=stack.pop(), c=s&7, p=s>>>3, b=p%D, a=(p-b)/D;
    const ha=c&1, hb=(c>>1)&1, at=A.tab[a], bt=B.tab[b];
    let live=false;
    count++;
    for (const t of at.local[ha]) { live=true; add(t>>1,b,(c&~1)|(t&1)); }
    for (const t of bt.local[hb]) { live=true; add(a,t>>1,(c&~2)|((t&1)<<1)); }
    for (const t of core[c]) { live=true; add(a,b,t); }
    // 片端が枝の根、中央がそのハブ、もう片端が中央3頂点のいずれか。
    if (ha) for (const z of nbr[0]) for (const t of at.root[1-((c>>z)&1)]) {
      live=true; add(t,b,c^1^(1<<z));
    }
    if (hb) for (const z of nbr[1]) for (const t of bt.root[1-((c>>z)&1)]) {
      live=true; add(a,t,c^2^(1<<z));
    }
    if (!live) best=Math.max(best,at.count+bt.count+ha+hb+((c>>2)&1));
  }
  return [best,count];
}

const cases=[[1,2],[2,2],[3,2],[4,2],[2,3],[3,3],[2,1],[3,1],
             [5,2],[6,2],[7,2],[8,2]];
for (const [m,l] of cases) {
  const S=side(Array(m).fill(l));
  print([m+','+l,solve(S,S,true),solve(S,S,false)]);
}
const A=side([2,3,2]), B=side([3,2,2]);
print(['mixed',solve(A,B,true),solve(A,B,false)]);
```

## 仕事2 − 文献確認

**確認した文献では、§5 (i) と (ii) の該当部分に対する既刊の解答は見つかりませんでした。** 最も直接的な証拠は de Wiljes–Kreh の2023年のサーベイです。両問を §7.1 に未解決問題として再掲し、調査対象時点では減少幅1の例しか知られていないと明記しています。ただし、このサーベイの調査範囲は2021年12月までです。 [サーベイ著者最終稿、§7.1](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=122)

| 文献 | 確認した箇所と結果 |
|---|---|
| R. A. Beeler・T. K. Rodriguez, *Fool’s solitaire on graphs*, **Involve** 5(4), 473–480 (2012) | §5、pp. 478–479、図3。6頂点以下の連結グラフの探索で、辺1本の削除により \(F_s\) が下がる3例を報告。いずれも減少幅は1。その直後に (i)、(ii) を提示。 [原論文](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=8) |
| R. A. Beeler, *Peg Solitaire on Graphs: 2015 and Beyond!*（2015年3月28日講演）および *Peg Solitaire on Graphs: Results, Variations, and Open Problems*（2017年4月20日講演） | それぞれスライド28、78。どのグラフで辺削除が \(F_s\) を下げるか、どれだけ下がるかを未解決問題として掲げ、原論文の3例を再掲。 [2015年資料](https://faculty.etsu.edu/beelerr/huntsville-talk.pdf#page=28)、[2017年資料](https://faculty.etsu.edu/beelerr/pegsol-talk-wcu.pdf#page=78) |
| S. Loeb・J. Wise, *Fool’s solitaire on joins and Cartesian products of graphs*, **Discrete Mathematics** 338(3), 66–71 (2015) | arXiv版 §§2–4。結合グラフの \(F_s\) を決定し、直積について完全グラフを因子とする場合の公式や積による下界を与える。原論文 §5 の**直積に関する別の問い**への部分解答であり、辺削除の (i)、(ii) への解答は arXiv 本文にない。 [arXiv:1402.7105](https://arxiv.org/pdf/1402.7105) |
| R. A. Beeler・C. A. Walvoort, *Peg solitaire on trees with diameter four*, **Australasian Journal of Combinatorics** 63(3), 321–332 (2015) | §4、定理4.1、pp. 329–331。直径4の木の \(F_s\) を求め、\(\alpha(G)-F_s(G)\) がいくらでも大きくなると示す。これは同一グラフ上での差であり、辺削除前後の \(F_s\) の差ではない。 [論文本文](https://ajc.maths.uq.edu.au/pdf/63/ajc_v63_p321.pdf#page=9) |
| J.-H. de Wiljes・M. Kreh, *Peg solitaire on banana trees*, **Bulletin of the ICA** 90, 63–86 (2020) | §3末尾、pp. 80–81 の非有界性は、辺追加による**最小**残存数 \(P_s\) の改善について。§4、系4.6は banana tree の**最大**残存数 \(F_s\) を決定するが、辺削除前後の \(F_s\) は比較していない。 [§3末尾](https://bica.the-ica.org/Volumes/90/Reprints/BICA2019-23-Reprint.pdf#page=21)、[系4.6](https://bica.the-ica.org/Volumes/90/Reprints/BICA2019-23-Reprint.pdf#page=24) |
| R. A. Beeler・A. D. Gray, *Examples of Edge Critical Graphs in Peg Solitaire*, in *Combinatorics, Graph Theory and Computing*, 157–169 (2022) | 定理4、pp. 162–163 は葉を付けた完全二部グラフの \(F_s\) の公式。直後の §3 の *edge critical* は、辺追加で1駒にできるかなどの**可解性**が変わるという意味。§5 (i)、(ii) の解答ではない。 [出版社書誌](https://link.springer.com/chapter/10.1007/978-3-031-05375-7_12)、[本文の複製](https://www.scribd.com/document/915826924/978-3-031-05375-7) |
| J.-H. de Wiljes・M. Kreh, *Making graphs solvable in peg solitaire*, **Electronic Journal of Graph Theory and Applications** 10(2), 375–383 (2022) | 冒頭の定義と本文の結果は、1駒にできるようにするための最小追加辺数 \(ms(G)\) について。\(F_s\) の辺削除問題とは別。 [論文本文](https://www.ejgta.org/index.php/ejgta/article/download/1028/pdf_228) |
| J.-H. de Wiljes・M. Kreh, *Peg solitaire on graphs — A survey*, **Asian-European Journal of Mathematics** 16(4), 2350059 (2023) | **§7.1 に (i)、(ii) の両方が未解決として載っている。** Kreh の2024年の habilitation thesis *Tales of Math Island* に収録された著者最終稿で確認。 [著者最終稿、PDF 122ページ](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=122)、[収録元書誌](https://hilpub.uni-hildesheim.de/entities/publication/4e1fe083-5bba-42c1-9b57-19bda3432d84) |
| M. Kreh・J.-H. de Wiljes, *Peg solitaire on line graphs*, **Transactions on Combinatorics** 13(3), 257–277 (2024) | §5 は完全グラフや完全二部グラフなどの線グラフの \(F_s\) を計算。元のグラフの辺を消すことは線グラフでは**頂点**削除に当たり、今回の問いへの直接の解答ではない。 [収録本文、§5](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=205) |
| M. Kreh, *Pagoda functions for peg solitaire on graphs*, **Discrete Applied Mathematics** 358, 184–202 (2024) | 系4–6などで重み関数を使って最小残存数 \(P_s\) を下から評価。今回の \(F_s\) の辺削除問題への解答は確認できなかった。 [収録本文、p. 201](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=240) |

**未確認の点**

- C. A. Walvoort, *Peg Solitaire on Trees with Diameter Four*（ETSU修士論文、2013年）は、公開抜粋で第6章が直径4の木の fool’s solitaire を扱うことを確認しました。大学の全文PDFは取得できず、学位論文全体は未確認です。 [大学書誌](https://dc.etsu.edu/etd/1113/)、[本文抜粋](https://www.academia.edu/97404779/Peg_Solitaire_on_Trees_with_Diameter_Four)
- A. D. Gray, *Extremal Results for Peg Solitaire on Graphs*（ETSU修士論文、2013年）と、Beeler–Gray の同名論文（**Bulletin of the ICA** 77, 30–42, 2016）は全文未確認です。2023年サーベイ §7 は前者を葉付き完全二部グラフ、後者を葉付き完全グラフの \(F_s\) の出典として挙げています。 [修士論文書誌](https://dc.etsu.edu/etd/2274/)、[2016年論文書誌](https://www.researchgate.net/publication/310167218_Extremal_Results_for_Peg_Solitaire_on_Graphs)、[サーベイ §7](https://hilpub.uni-hildesheim.de/server/api/core/bitstreams/07e85a55-88c5-4977-827a-c31bc92faf9e/content#page=121)
- Beeler–Walvoort, *Packages and purges for peg solitaire on graphs*（**Congressus Numerantium** 218, 33–42, 2013）は書誌のみ確認。Beeler の2022年講演 *Peg Solitaire on Graphs: A Retrospective with Open Problems* は要旨のみ確認で、辺削除についての発言は未確認です。 [巻目次](https://combinatorialpress.com/cn/vol218/)、[講演要旨](https://www.uni-hildesheim.de/media/fb4/mathematik/arbeitsgruppen/Mathematik_1/Kreh/invitationOSPSOG.pdf#page=3)

記憶だけに基づく文献記述はありません。原論文 (ii) 後半の密度 \(ED(n)/i(n)\) については、結論を確認していません。

## 補足 − 指定のグラフ族からの独立証明

既刊の解答は確認できませんでしたが、指定のグラフ族そのものから、**(i) 減少幅に定数上限はなく、(ii) むしろすべての \(n\ge33\) で \(ED(n)>0\)** と示せます。以下は文献の結論ではなく、今回の独立な導出です。

各枝に葉が2枚以上あるとし、葉の総数を \(L\) とします。左右の枝数はそれぞれ \(m\) で、枝ごとの葉数は不揃いでも構いません。駒と穴を入れ替えて手順を逆にすると合法手列になるので、独立集合 \(S\) が1穴初期状態から到達できる終局であることと、その補集合 \(V\setminus S\) から1駒まで減らせることは同値です。 [Beeler–Rodriguez、系1.2](https://msp.org/involve/2012/5-4/involve-v5-n4-p08-p.pdf#page=3)

**\(G\) では \(F_s(G)=L+1\)。** 終局は独立集合なので、各枝からは高々その葉数、三角形 \(abd\) からは高々1駒です。等号を得るには、全葉と \(d\) を終局候補にします。その補集合には全枝の根と \(a,b\) に駒があります。三つ組を跳躍 \((x,y,z)\) として、まず \((u_1,a,d),(w_1,b,a)\)、次に \(i=2,\ldots,m\) について \((u_i,a,b),(w_i,b,a)\) を順に行います。最後に \((a,d,b)\) で1駒になります。

**\(T\) では \(F_s(T)\le L+2-\lceil(m-1)/3\rceil\)。** 二部集合を \(X=\{d,u_i,w_j\}\)、\(Y=\{a,b\}\cup\{\text{全葉}\}\) とします。終局 \(S\) の補集合から1駒にする手順を考え、開始時の \(Y\) 上の駒数を \(q\) とします。中央が \(Y\) の跳躍は \(Y\) 上の駒を1枚減らし、中央が \(X\) の跳躍ではその枚数が変わりません。したがって、中央が \(Y\) の跳躍は高々 \(q\) 回です。

- 補集合の開始時に「根に駒があり、葉が全部空」の枝を数えます。この条件を満たさない枝には必ず葉に駒があります。根が空なら根は \(S\) に属し、独立性によりその葉はすべて補集合に入るからです。従って、条件を満たさない枝は高々 \(q\) 本です。
- 条件を満たす枝のうち、根の駒が最後まで消えない枝は高々1本です。根の駒が初めて跳び元として消える枝は、中央が \(Y\) の跳躍を使うので高々 \(q\) 本です。
- 残りの枝では、根の駒が初めて消えるのは、ハブから根を越えて葉に着地するときです。その後に根が埋まらなければ、その葉の駒は動けません。このまま最後まで残る枝は高々1本で、他の枝にはそれぞれ根を埋める、中央が \(Y\) の跳躍が必要です。従ってこの場合は高々 \(q+1\) 本です。

以上より \(2m\le 3q+2\) です。一方、\(t=|S\cap X|\)、\(k=L+2-|S|\) と置くと \(q=k+t\) です。\(S\cap X\) の各頂点は、互いに重ならない \(Y\) の2頂点を \(S\) から排除します。枝の根ならその葉2枚、\(d\) なら \(a,b\) です。よって \(2t\le q\)、従って \(q\le2k\) です。合わせると \(2m\le6k+2\) となり、主張の上界が出ます。

結局、辺 \(ab\) だけを消したときの減少幅は
\[
F_s(G)-F_s(T)\ \ge\ \left\lceil\frac{m-1}{3}\right\rceil-1 .
\]
全枝の葉を2枚に固定して \(m\) を増やせば、減少幅は非有界です。また \(m=5\) ならこの下界は1で、全枝2葉の33頂点から任意の枝に葉を足しても証明はそのまま通ります。したがって、**各 \(n\ge33\) に、辺1本の削除で連結性を保ったまま \(F_s\) が下がる例があります。**