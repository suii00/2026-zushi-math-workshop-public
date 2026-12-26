#!/usr/bin/env python3
"""Attach human-readable proof explanations to the private upload payload."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "papers" / "sum-permutation-classification" / "prove2me"
OUT = HERE / "solution_explanations"

NOTES = {
"SumPerm.canonicalPrefix_inter_le": r"Take the least index $j$ with $n'<a_j$. Minimality gives $a_{j-1}\le n'$ when $j>0$, and the recurrence then yields $a_j\le2n'$. Strict monotonicity shows that no later term lies in $[2,2n']$, so the truncated set is exactly the prefix ending at $a_j$.",
"SumPerm.canonicalPrefix_unique": r"Use strong induction on $m$. The only canonical prefix with maximum $2$ is $\{2\}$. For $m>2$, removing the maximum leaves a prefix with maximum $\lfloor(m+1)/2\rfloor$, independently of the chosen prefix; the induction hypothesis identifies the two reduced prefixes, and restoring $m$ finishes the argument.",
"SumPerm.canonicalSeq_unique_in_dyadic": r"Choose the least index $k$ with $n<a_k$. If $k=0$, then $a_k=2\le2n$; otherwise minimality gives $a_{k-1}\le n$, hence $a_k\le2a_{k-1}\le2n$. Every later term is strictly above $2n$ by the recurrence and monotonicity, which proves uniqueness.",
"SumPerm.det_sumMatrix_eq_sign": r"Expand the determinant over all permutations. The product associated with $\sigma$ is nonzero exactly when $\sigma$ is a sum-permutation. Uniqueness therefore eliminates every term except the one indexed by $\pi$, whose product is $1$ and whose coefficient is $\operatorname{sgn}(\pi)$.",
"SumPerm.hasUniqueInDyadic_iff_ncard": r"Apply the characterization of a set of cardinality one as a singleton. In one direction, uniqueness shows that every member of the interval equals the chosen witness; in the other, the singleton witness supplies both existence and uniqueness.",
"SumPerm.involution_sign_eq_neg_one_pow": r"Proceed by strong induction on the number $m$ of moved points. If $m=0$, the permutation is the identity. Otherwise choose $a$ and $b=\pi(a)\ne a$, and compose with the transposition $(a\ b)$ so that these two points become fixed. The new involution has $m-2$ moved points and opposite sign, so the induction hypothesis gives both conclusions.",
"SumPerm.isCanonicalSet_iff_sdiff": r"A canonical sequence never contains $1$. Consequently, removing $\{1\}$ from $\operatorname{range}(a)\cup T$ leaves exactly $\operatorname{range}(a)$. Conversely, given the range equality, take $T=S\cap\{1\}$ and recover the canonical-set decomposition.",
"SumPerm.reflection_forced_on_upper": r"Write $a$ as the successor of the preceding prefix value $b$. Rows whose indices force a sum greater than $b$ must map to $a$, and the same argument applied to the inverse permutation forces the corresponding columns. Distinguish $a=2b-1$ from $a=2b$; the single remaining index in the odd case is forced by applying the inverse condition at $b$.",
"SumPerm.uniqueSumPerm_involution": r"The defining sum condition is symmetric, so $\pi^{-1}$ is a sum-permutation whenever $\pi$ is. Both $\pi$ and $\pi^{-1}$ must therefore equal the unique witness, and transitivity gives $\pi^{-1}=\pi$.",
"SumPerm.canonicalRestrictions_bijOn": r"First identify the image of $(N,2N]$ under $m\mapsto P(m)$ with the restriction set. A canonical set restricts to a canonical prefix, while every such prefix extends to its full canonical sequence. Injectivity follows because $m$ is recovered as the maximum of $P(m)$; surjectivity is the image identification.",
"SumPerm.canonicalSet_imp_uniqueInDyadic": r"Write $S\setminus\{1\}$ as the range of a canonical sequence and apply the sequence-level dyadic uniqueness theorem. Since $1$ cannot lie in $(n,2n]$ for $n\ge1$, restoring the optional subset of $\{1\}$ does not change either existence or uniqueness.",
"SumPerm.det_sumMatrix_eq_neg_one_pow": r"The unique permutation is an involution. Its moved-point count is the complement of its fixed-point count, namely $n-F(n)$. Combine the determinant-as-sign identity with the involution-sign formula to obtain evenness and the displayed power of $-1$.",
"SumPerm.reflection_unique": r"Use strong induction on $n$. For existence, paste a solution on the lower block to the reflection on the upper block; the lower instance is obtained by prefix truncation and the induction hypothesis. For uniqueness, the forcing theorem fixes the upper block, while restriction to the lower block and the induction hypothesis determine the remainder.",
"SumPerm.uniqueInDyadic_imp_canonicalSet": r"Let $f(m)$ be the unique element of $S\cap(m,2m]$, and generate a sequence recursively by applying $f$ starting at $2$. Uniqueness at $a_i-1$ forces each successor to be either $2a_i-1$ or $2a_i$. The resulting increasing sequence exhausts $S\setminus\{1\}$: for any $x$, choose the first sequence term at least $x$ and apply interval uniqueness again.",
"SumPerm.canonicalRestrictions_ncard": r"Transport cardinality along the explicit bijection from $(N,2N]$ to the restriction set. The image has the same cardinality as the interval, and the finite integer interval $(N,2N]$ has exactly $N$ elements.",
"SumPerm.canonicalSet_imp_uniqueSumPerm": r"For each $n$, select the unique canonical-sequence term in $(n,2n]$ and form its finite prefix. The range representation identifies this prefix with $S\cap[2,2n]$. The Reflection Lemma then supplies exactly one sum-permutation at that size.",
"SumPerm.reflection_structure": r"Paste $\pi'$ on the lower block to the upper reflection. Uniqueness in the Reflection Lemma identifies the given $\pi$ with this pasted permutation. Evaluating the pasted map on the two blocks gives precisely the two claimed formulas.",
"SumPerm.two_matchings_of_extra": r"Start with the canonical solution $\pi_1$. If $2n\in E$, extend a solution at size $n-1$ by fixing the last point. Otherwise $2n-1\in E$, and one extends a solution at size $n-2$ by exchanging the last two points (with $n=2$ handled directly). The final value of $\pi_2$ differs from that of $\pi_1$, since the disjointness hypothesis excludes equality of the relevant sums.",
"SumPerm.canonicalSet_reflection_recursion": r"Paste $\pi'$ on the lower block to the upper reflection. Canonicity gives uniqueness at size $n$, so the given $\pi$ equals this pasted map. The two blockwise evaluations are then immediate.",
"SumPerm.det_sumMatrix_pm_one": r"Canonicity supplies a unique sum-permutation, and the determinant therefore equals its sign. The sign of a permutation is a unit in $\{\pm1\}$, giving the required disjunction.",
"SumPerm.pow_two_add_one_hasUniqueSumPerm": r"The sequence $a_i=2^i+1$ satisfies $a_0=2$ and $a_{i+1}=2a_i-1$. Its range is exactly $\{2^k+1:k\ge0\}$, so the set is canonical and the general sufficiency theorem applies.",
"SumPerm.pow_two_hasUniqueSumPerm": r"The sequence $a_i=2^{i+1}$ satisfies $a_0=2$ and $a_{i+1}=2a_i$. Its range is exactly the positive powers of two, so the set is canonical and has a unique sum-permutation at every positive size.",
"SumPerm.uniqueSumPerm_prefix": r"Induct on $n$. At $n=1$, uniqueness forces $2\in S$ and the prefix is $\{2\}$. In the step, split the new interval into the old prefix and a subset $E$ of the two new boundary values. If $E$ is nonempty, the Two-Matching Lemma contradicts uniqueness; hence $E$ is empty. The remaining boundary element, when present, is precisely an admissible successor of the old maximum.",
"SumPerm.uniqueSumPerm_imp_uniqueInDyadic": r"Represent $S\cap[2,2n]$ as a canonical prefix with maximum $a\in(n,2n]$. The maximum belongs to the dyadic interval. Any earlier prefix value is at most $n$, because its successor is at least twice its value minus one and the prefix ends at $a\le2n$; this proves uniqueness.",
"SumPerm.classification_iff": r"Combine the four implication lemmas: unique sum-permutability gives dyadic uniqueness, dyadic uniqueness gives canonicity, canonicity gives unique sum-permutability, and canonicity also gives dyadic uniqueness directly. These implications yield the two equivalences in the conclusion.",
"SumPerm.uniqueSumPerm_imp_canonicalSet": r"First derive unique membership in every dyadic interval from unique sum-permutability. Then apply the interval-to-canonical theorem, using the same positivity hypothesis.",
"SumPerm.classification_iff_ncard": r"Rewrite the dyadic uniqueness predicate using its equivalent `Set.ncard` formulation. The goal is then exactly the classification theorem in existence–uniqueness form.",
"SumPerm.goodRestrictions_bijOn": r"Use the classification equivalences in both directions to identify the restriction set defined by unique sum-permutability with the restriction set defined by canonicity. Positivity is preserved by the canonical representation. The explicit canonical-restriction bijection then applies unchanged.",
"SumPerm.goodRestrictions_ncard": r"Transport cardinality along the bijection for admissible restrictions. Its domain is the integer interval $(N,2N]$, whose cardinality is $N$.",
}


def main():
    path = HERE / "upload_payloads.json"
    payload = json.loads(path.read_text())
    problems = {p["theorem_name"]: p for p in payload["problems"]}
    assert set(NOTES) == set(problems)
    OUT.mkdir(exist_ok=True)
    for solution in payload["solutions"]:
        name = solution["theorem_name"]
        problem = problems[name]
        parts = [problem["natural_language_statement"], "## Proof idea\n\n" + NOTES[name]]
        deps = solution["node_dependencies"]
        if deps:
            bullets = "\n".join(f"- `{d}` — {problems[d]['theorem_title']}" for d in deps)
            parts.append("## Reduction structure\n\nThe uploaded proof uses the following platform lemmas, each already verified before its parent is submitted:\n\n" + bullets + "\n\nThese imported statements supply exactly the reduction steps described above; the proof does not import its own target.")
        else:
            parts.append("## Formalization note\n\nThis is a direct proof. Its custom definitions come from the uploaded `Definitions` bundles, and it has no theorem-node prerequisites.")
        text = "\n\n".join(parts) + "\n"
        assert len(text) <= 50000
        out = OUT / (name.replace(".", "_") + ".md")
        out.write_text(text)
        solution["explanation_file"] = str(out.relative_to(ROOT))
    path.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n")
    print(f"Wrote {len(payload['solutions'])} proof explanations")


if __name__ == "__main__":
    main()
