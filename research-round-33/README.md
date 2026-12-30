# 第33巡　問題13の指定穴と指定根

2026年12月30日。[ずしフェス問題13](https://zushi-math-workshop.hora-algebra.chatgpt.site/problems/fools-solitaire/)の自由な一穴の問題は[外部の公開証明](../lean/solitaire-half-audit/README.md)で解決済み。ここでは指定根の費用 $m$ と独立数 $\alpha$、点数 $n$ に対し $d=m+\alpha-n$ と置く。[前巡](../research-round-32/matching/Odd.md)の範囲は $11/3\le\gamma=1/\sup(d/n)\le5$ である。

- [三穴条件の一般証明](branches/Triple.md)では、半分を割るには全ての最大独立集合に必ず入る三点が二点にしか接しないことを示した。分数完全マッチングのある成分で、四点の道の初めの三点を空にすれば、独立数が偶数のときその半分以上を残せる。
- [独立な六点を外へマッチできる十四点までの成分](counter/Fourteen.md)で、三穴から三駒以上を残せることを検査した。初期の二端点はその独立集合に含める。手順の再生と連結な入力数の包除計算を分けた。

検査の適用範囲と追試手順は各報告に記す。AI による研究であり、人による査読は未了である。
