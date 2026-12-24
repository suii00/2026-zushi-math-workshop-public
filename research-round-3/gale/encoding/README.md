# 1,535,997個の識別子をGaleの入力語に変換する

ローカルのLean 4.35.0とMathlib v4.35.0で、Open Math OSの最終ZIPから取り出した `GaleLowerBound.lean` をそのままインポートした。公開モデルと同じ下位桁先行の `Gale.decode`、正規入力の述語 `Gale.NormalWord`、範囲を表す `Gale.InBox` を使う。[Open Math OSの証明ZIP](../gale-round3-final.zip)・[公表短報の定理](https://zushi-math-workshop.hora-algebra.chatgpt.site/notes/gale-finite-machines.pdf#page=2)

**接頭辞を数える。** 幅 $w$、整数ID $i$ を、基数 $R=2^w$ の4桁 $(a,b,c,d)$ に戻す。$a$ がIDの最上位桁、$d$ が最下位桁である。この4数の各ビットを下から同時に読んだ $w$ 列の語が実際の接頭辞になる。`decode_encode` は元の4数が復元されることを示す。幅は語の長さから、IDはその4数を再度基数 $R$ で詰めて復元できるので、幅タグつきの有効な識別子から語への写像は単射。幅1〜5の1,118,480語と保存マスクから得た幅6の417,517語を合わせ、`actual_word_inventory` は実際の入力語のリストの `Nodup` と長さ1,535,997を一つの定理で証明する。[符号化と単射](PrefixEncoding.lean)・[具体名簿の定理](ActualWords.lean)・[C++の元の識別子](../../../research-round-1/02-audit/verify_domain.cpp)

**共通接尾辞での正規性。** 長さ $h+1$ の接尾辞が表す4山を $0<A<B<C<D<2^{h+1}$ とし、最上位に実際の1ビットがある条件 $2^h\le D$ を課す。語長の合計が10以下なら、任意の名簿の接頭辞にこの接尾辞を加えた語は正規であり、復号値は正・狭義昇順で各山が1,023以下になる。`actual_completion` は接頭辞と接尾辞の両方を全称量化する。証明は低位各山が $R$ 未満であることと、原版の恒等式 $\operatorname{decode}(p\mathbin{+\!+}s)_j=\operatorname{decode}(p)_j+R\operatorname{decode}(s)_j$ を使う。同じ高位4数を接尾辞に取れば、前の接頭辞の幅が異なっても同じ列を後続させられる。[具体名簿の正規性定理](ActualWords.lean)

状態下界に向けて残る証明義務を `GameWitnesses actualWords` と明記した。異なる実際の接頭辞の各対で、続けた2局面の真の勝敗が異なる許容接尾辞の存在を求める。`state_bound_of_game_witnesses` はこれを仮定すれば、どの正しいDFAでも1,535,997状態以上になることを証明する。この仮定自体のカーネル証明は残る。[未解決の識別証書](../README.md)

リポジトリ直下から、Mathlib v4.35.0の環境で次を実行する。8個のマスクモジュール、名簿、ZIP内の原版、符号化、具体定理の順にビルドする。[再現スクリプト](verify.py)・[ビルドログ](build.log)

```sh
lake --dir /path/to/mathlib4-v4.35.0 env python3 -B research-round-3/gale/encoding/verify.py
```
