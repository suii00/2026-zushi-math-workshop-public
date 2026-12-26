#!/usr/bin/env python3
"""Build private Prove2Me payloads with commit-pinned Paper 1 provenance."""
from __future__ import annotations

import json
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / "papers" / "sum-permutation-classification" / "prove2me"
WORKSPACE = ROOT / "prove2me_workspace"
COMMIT = "e956b020e090819cddb38ff007dfc980ec3965fd"
REPO = "https://github.com/suii00/2026-zushi-math-workshop-public"
BLOB = f"{REPO}/blob/{COMMIT}"
ENV = "0df444a360eaa60ab8c11dca51a86af692955474"
TAGS = ["sum-permutation-classification", "combinatorics", "permutations"]
PAPER = "Open Math OS Formalization Project, *A Complete Classification of Sum-Target Sets Admitting a Unique Permutation for Every $n$*"


def md(s: str) -> str:
    return textwrap.dedent(s).strip()


SUM = md(r"""
For a set $S\subseteq\mathbb{N}$ and $n\ge1$, a **sum-permutation** for $S$ on $[n]=\{1,\ldots,n\}$ is a permutation $\pi$ such that $i+\pi(i)\in S$ for every $i\in[n]$. The formalization represents $i\in[n]$ by a zero-based finite index and evaluates the corresponding sum as $(i+1)+(\pi(i)+1)$.
""")

CSEQ = md(r"""
A **canonical sequence** $(a_i)_{i\ge0}$ satisfies $a_0=2$ and
$$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\ge0).$$
A **canonical set** is $S=\{a_i:i\ge0\}\cup T$ for such a sequence and some $T\subseteq\{1\}$. This zero-based convention is the paper's one-based convention shifted by one.
""")

PREFIX = CSEQ + "\n\n" + md(r"""
A **canonical prefix with maximum $m$** is a finite set $P=\{a_0,\ldots,a_k\}$ obtained from a canonical sequence with $a_k=m$.
""")

MATRIX = md(r"""
Write $A_n(S)$ for the $n\times n$ integer matrix whose $(i,j)$-entry is $1$ when $i+j\in S$ and $0$ otherwise, using $1\le i,j\le n$.
""")

# name: (title, paper item, natural-language statement)
M = {
"SumPerm.canonicalPrefix_inter_le": (
    "Canonical-prefix truncation", "Lemma 2.3 (Prefix truncation)",
    PREFIX + "\n\n" + md(r"""
    Let $P$ be a canonical prefix with maximum $m$, and let $n'\ge1$ satisfy $n'<m$. Then there exists an integer $m'$ such that
    $$n'<m'\le2n',$$
    and $P\cap[2,2n']$ is a canonical prefix with maximum $m'$.

    This truncation statement supplies the smaller canonical prefix needed by the reflection and two-matching arguments.
    """)),
"SumPerm.canonicalPrefix_unique": (
    "Uniqueness of a canonical prefix with a prescribed maximum", "Proposition 6.1(a)",
    PREFIX + "\n\n" + md(r"""
    For every natural number $m$ and all sets $P_1,P_2\subseteq\mathbb{N}$, if both are canonical prefixes with maximum $m$, then
    $$P_1=P_2.$$

    Thus the notation $P(m)$ is well-defined whenever such a prefix exists. For $m<2$, the hypotheses are vacuous.
    """)),
"SumPerm.canonicalSeq_unique_in_dyadic": (
    "The unique dyadic element of a canonical sequence", "Lemma 2.2, sequence form",
    CSEQ + "\n\n" + md(r"""
    For every canonical sequence $(a_i)$ and every $n\ge1$, there is exactly one index $k$ such that
    $$n<a_k\le2n.$$

    This is the sequence-level interval property underlying the dyadic characterization of canonical sets.
    """)),
"SumPerm.det_sumMatrix_eq_sign": (
    "The determinant of the sum-indicator matrix equals the permutation sign", "Corollary 3.3, sign identity",
    SUM + "\n\n" + MATRIX + "\n\n" + md(r"""
    Let $\pi$ be a sum-permutation for $S$ on $[n]$, and suppose it is the only such permutation. Then
    $$\det A_n(S)=\operatorname{sgn}(\pi).$$

    The uniqueness hypothesis makes precisely one permutation contribute to the determinant expansion.
    """)),
"SumPerm.hasUniqueInDyadic_iff_ncard": (
    "Unique dyadic membership in interval and cardinality form", "Theorem 1.1(ii), equivalent formulation",
    md(r"""
    Let $S\subseteq\mathbb{N}$. The following are equivalent:

    1. For every $n\ge1$, there is exactly one $a\in\mathbb{N}$ satisfying $a\in S$ and $n<a\le2n$.
    2. For every $n\ge1$,
    $$|S\cap(n,2n]|=1.$$

    No positivity hypothesis on $S$ is needed for this equivalence. It translates between the existence–uniqueness predicate and the cardinality predicate used by the headline theorem.
    """)),
"SumPerm.involution_sign_eq_neg_one_pow": (
    "The sign of an involution from its moved-point count", "Corollary 3.3, involution-sign calculation",
    md(r"""
    Let $\alpha$ be a finite type with decidable equality, let $\pi$ be a permutation of $\alpha$, and let $m$ be the cardinality of its moved-point set $\{x:\pi(x)\ne x\}$. If $\pi(\pi(x))=x$ for every $x$, then $m$ is even and
    $$\operatorname{sgn}(\pi)=(-1)^{m/2}.$$

    In particular, $m=0$ gives the identity permutation and sign $1$. This converts an involution's cycle structure into the exponent used in the determinant formula.
    """)),
"SumPerm.isCanonicalSet_iff_sdiff": (
    "Canonical sets by removing the optional element one", "Definition 2.1(b), equivalent formulation",
    CSEQ + "\n\n" + md(r"""
    For every $S\subseteq\mathbb{N}$, $S$ is canonical if and only if there is a canonical sequence $(a_i)$ such that
    $$S\setminus\{1\}=\{a_i:i\ge0\}.$$

    This formulation isolates the optional element $1$ and is often more convenient than carrying an auxiliary set $T\subseteq\{1\}$.
    """)),
"SumPerm.reflection_forced_on_upper": (
    "Forced reflection on the upper block", "Lemma 3.1, forcing step",
    SUM + "\n\n" + PREFIX + "\n\n" + md(r"""
    Let $n\ge2$, let $P$ be a canonical prefix with maximum $a$, where $n<a\le2n$, and let $\pi$ be any sum-permutation for $P$ on $[n]$. Then
    $$\pi(i)=a-i\qquad\text{whenever }a-n\le i\le n.$$

    The formal statement writes the same bounds and values with zero-based indices. This identifies the permutation uniquely on the upper block.
    """)),
"SumPerm.uniqueSumPerm_involution": (
    "A unique sum-permutation is an involution", "Theorem 3.2, involution property",
    SUM + "\n\n" + md(r"""
    Suppose $S$ has exactly one sum-permutation on $[n]$, and let $\pi$ be that permutation. Then
    $$\pi^{-1}=\pi.$$

    The conclusion is valid for every $n$, including the empty permutation on $[0]$ when the uniqueness hypothesis is supplied.
    """)),
"SumPerm.canonicalRestrictions_bijOn": (
    "Canonical restrictions biject with a dyadic interval", "Proposition 6.1(b), canonical-set form",
    PREFIX + "\n\n" + md(r"""
    For $m\ge2$, let $P(m)$ denote the unique canonical prefix with maximum $m$; outside this domain the formal definition returns $\varnothing$. Let $\mathcal R_N$ be the set of restrictions $S\cap[2,2N]$ as $S$ ranges over canonical sets. For every $N\ge1$, the map
    $$m\longmapsto P(m)$$
    is a bijection from $(N,2N]$ onto $\mathcal R_N$.

    This is the explicit bijection behind the exact count of canonical restrictions.
    """)),
"SumPerm.canonicalSet_imp_uniqueInDyadic": (
    "Canonical sets satisfy the dyadic uniqueness condition", "Lemma 2.2",
    CSEQ + "\n\n" + md(r"""
    If $S$ is canonical, then for every $n\ge1$ there is exactly one $a\in S$ such that
    $$n<a\le2n.$$

    This proves the implication from the canonical-set condition to the interval condition in the classification theorem.
    """)),
"SumPerm.det_sumMatrix_eq_neg_one_pow": (
    "Determinant formula using fixed points", "Corollary 3.3",
    SUM + "\n\n" + MATRIX + "\n\n" + md(r"""
    Let $\pi$ be the unique sum-permutation for $S$ on $[n]$, and let $F(n)$ be its number of fixed points. Then $n-F(n)$ is even and
    $$\det A_n(S)=(-1)^{(n-F(n))/2}.$$

    The subtraction and division are taken in the natural numbers; the asserted evenness makes the exponent exact.
    """)),
"SumPerm.reflection_unique": (
    "The Reflection Lemma: existence and uniqueness", "Lemma 3.1",
    SUM + "\n\n" + PREFIX + "\n\n" + md(r"""
    Let $n\ge1$, let $P$ be a canonical prefix with maximum $a$, where $n<a\le2n$, and suppose $S\cap[2,2n]=P$. Then there is exactly one sum-permutation for $S$ on $[n]$.

    The statement applies uniformly for $n\ge1$, including the one-element base case. It is the existence–uniqueness component of the Reflection Lemma.
    """)),
"SumPerm.uniqueInDyadic_imp_canonicalSet": (
    "The dyadic interval condition implies canonicity", "Proposition 5.1",
    CSEQ + "\n\n" + md(r"""
    Let $S\subseteq\mathbb{Z}_{>0}$. If for every $n\ge1$ there is exactly one $a\in S$ with $n<a\le2n$, then $S$ is canonical.

    Positivity is an explicit hypothesis: it excludes the irrelevant element $0$, which would otherwise distinguish the natural-number encoding from the paper's setting.
    """)),
"SumPerm.canonicalRestrictions_ncard": (
    "There are exactly $N$ canonical restrictions", "Proposition 6.1(b), canonical-set count",
    CSEQ + "\n\n" + md(r"""
    Let $\mathcal R_N=\{S\cap[2,2N]:S\text{ is canonical}\}$. For every $N\ge1$,
    $$|\mathcal R_N|=N.$$

    The cardinality is finite and is represented by `Set.ncard` in the formal statement.
    """)),
"SumPerm.canonicalSet_imp_uniqueSumPerm": (
    "Canonical sets admit a unique sum-permutation at every size", "Theorem 3.2, sufficiency",
    SUM + "\n\n" + CSEQ + "\n\n" + md(r"""
    If $S$ is canonical, then for every $n\ge1$ there is exactly one sum-permutation for $S$ on $[n]$.

    This is the sufficiency direction from the canonical-set condition to unique sum-permutability.
    """)),
"SumPerm.reflection_structure": (
    "The reflection structure on upper and lower blocks", "Lemma 3.1, structural clause",
    SUM + "\n\n" + PREFIX + "\n\n" + md(r"""
    Let $n\ge1$, let $P$ be a canonical prefix with maximum $a$, where $n<a\le2n$, and suppose $S\cap[2,2n]=P$. Let $\pi$ be a sum-permutation for $S$ on $[n]$, and let $\pi'$ be a sum-permutation for $P$ on $[a-n-1]$. Then
    $$\pi(i)=a-i\quad(a-n\le i\le n),$$
    and $\pi$ agrees with $\pi'$ on $[1,a-n-1]$. The lower interval is empty when $a=n+1$.

    The formal statement gives both block formulas simultaneously.
    """)),
"SumPerm.two_matchings_of_extra": (
    "The Two-Matching Lemma", "Lemma 4.1",
    SUM + "\n\n" + PREFIX + "\n\n" + md(r"""
    Let $n\ge2$, and let $P$ be a canonical prefix with maximum $a\in(n,2n]$. If $E\subseteq\{2n-1,2n\}$ is nonempty and disjoint from $P$, then $P\cup E$ admits at least two distinct sum-permutations on $[n]$:
    $$\exists\pi_1\ne\pi_2\quad\text{such that both are sum-permutations for }P\cup E.$$

    This obstruction is the key to the necessity direction of the classification.
    """)),
"SumPerm.canonicalSet_reflection_recursion": (
    "Explicit reflection recursion for canonical sets", "Theorem 3.2, recursion (3.1)",
    SUM + "\n\n" + CSEQ + "\n\n" + md(r"""
    Let $S$ be canonical, let $n\ge1$, and choose $a\in S$ with $n<a\le2n$. Let $\pi$ be a sum-permutation for $S$ on $[n]$, and let $\pi'$ be a sum-permutation for $S$ on $[a-n-1]$. Then
    $$\pi(i)=a-i\quad(a-n\le i\le n),$$
    and $\pi$ agrees with $\pi'$ on $[1,a-n-1]$. The second clause is vacuous when the lower interval is empty.

    This is the explicit reflection recursion stated in the paper.
    """)),
"SumPerm.det_sumMatrix_pm_one": (
    r"Canonical sum-indicator determinants are $\pm1$", "Corollary 3.3, sign specialization",
    MATRIX + "\n\n" + CSEQ + "\n\n" + md(r"""
    If $S$ is canonical and $n\ge1$, then
    $$\det A_n(S)\in\{1,-1\}.$$

    This is the determinant-magnitude consequence of the unique sum-permutation and involution properties.
    """)),
"SumPerm.pow_two_add_one_hasUniqueSumPerm": (
    r"Unique sum-permutations for $\{2^k+1:k\ge0\}$", "Example 1.2(b)",
    SUM + "\n\n" + md(r"""
    For
    $$S=\{2^k+1:k\ge0\}=\{2,3,5,9,17,\ldots\},$$
    there is exactly one sum-permutation for $S$ on $[n]$ for every $n\ge1$.

    This is the second extremal canonical family in the paper.
    """)),
"SumPerm.pow_two_hasUniqueSumPerm": (
    "Unique sum-permutations for powers of two", "Example 1.2(a)",
    SUM + "\n\n" + md(r"""
    For
    $$S=\{2^k:k\ge1\}=\{2,4,8,16,\ldots\},$$
    there is exactly one sum-permutation for $S$ on $[n]$ for every $n\ge1$.

    This recovers the powers-of-two example discussed in the paper.
    """)),
"SumPerm.uniqueSumPerm_prefix": (
    "Unique sum-permutability forces every finite prefix to be canonical", "Theorem 4.2, prefix statement",
    SUM + "\n\n" + PREFIX + "\n\n" + md(r"""
    Suppose $S$ has exactly one sum-permutation on $[n]$ for every $n\ge1$. Then for each $n\ge1$ there exists $a$ such that
    $$n<a\le2n,$$
    and $S\cap[2,2n]$ is a canonical prefix with maximum $a$.

    No positivity hypothesis is required for this prefix statement.
    """)),
"SumPerm.uniqueSumPerm_imp_uniqueInDyadic": (
    "Unique sum-permutability implies dyadic uniqueness", "Theorem 4.2, interval consequence",
    SUM + "\n\n" + md(r"""
    If $S$ has exactly one sum-permutation on $[n]$ for every $n\ge1$, then for every $n\ge1$ there is exactly one $a\in S$ satisfying
    $$n<a\le2n.$$

    This is the necessity implication from condition (i) to condition (ii) of the classification.
    """)),
"SumPerm.classification_iff": (
    "Classification of sum-target sets", "Theorem 1.1",
    SUM + "\n\n" + CSEQ + "\n\n" + md(r"""
    Let $S\subseteq\mathbb{Z}_{>0}$. The following three conditions are equivalent:

    1. For every $n\ge1$, there is exactly one sum-permutation for $S$ on $[n]$.
    2. For every $n\ge1$, there is exactly one $a\in S$ with $n<a\le2n$.
    3. $S$ is canonical.

    The formal result returns the conjunction of (i)$\leftrightarrow$(ii) and (ii)$\leftrightarrow$(iii). Its positivity hypothesis encodes $S\subseteq\mathbb{Z}_{>0}$.
    """)),
"SumPerm.uniqueSumPerm_imp_canonicalSet": (
    "Unique sum-permutability implies canonicity", "Theorem 4.2",
    SUM + "\n\n" + CSEQ + "\n\n" + md(r"""
    If $S\subseteq\mathbb{Z}_{>0}$ has exactly one sum-permutation on $[n]$ for every $n\ge1$, then $S$ is canonical.

    This completes the necessity direction from unique sum-permutability to the explicit canonical-set description.
    """)),
"SumPerm.classification_iff_ncard": (
    "Classification of sum-target sets admitting a unique sum-permutation", "Theorem 1.1",
    md(r"""
    Let $S\subseteq\mathbb{Z}_{>0}$. For an integer $n\geq 1$, a permutation $\pi$ of $[n]=\{1,\ldots,n\}$ is a **sum-permutation** for $S$ when $i+\pi(i)\in S$ for every $i\in[n]$. The following three conditions are equivalent:

    1. For every $n\geq 1$, there is exactly one sum-permutation for $S$ on $[n]$.
    2. For every $n\geq 1$, the intersection $S\cap(n,2n]$ has exactly one element.
    3. There are a sequence $(a_i)_{i\geq1}$ and a set $T\subseteq\{1\}$ such that $S=\{a_i:i\geq1\}\cup T$, $a_1=2$, and
    $$a_{i+1}\in\{2a_i-1,2a_i\}\qquad(i\geq1).$$

    The formal statement returns the conjunction of (i)$\leftrightarrow$(ii) and (ii)$\leftrightarrow$(iii), using `Set.ncard` for the finite cardinality in (ii). Its positivity hypothesis `hpos` encodes $S\subseteq\mathbb{Z}_{>0}$. The paper's sequence index $i\geq1$ corresponds to Lean's zero-based index, with `a 0 = 2`. This is the headline classification theorem for the sum-permutation project.
    """)),
"SumPerm.goodRestrictions_bijOn": (
    "Admissible restrictions biject with a dyadic interval", "Proposition 6.1(b), direct classification form",
    SUM + "\n\n" + PREFIX + "\n\n" + md(r"""
    For $m\ge2$, let $P(m)$ be the unique canonical prefix with maximum $m$. Let $\mathcal G_N$ be the set of restrictions $S\cap[2,2N]$ where $S\subseteq\mathbb{Z}_{>0}$ has exactly one sum-permutation on $[n]$ for every $n\ge1$. For every $N\ge1$, the map
    $$m\longmapsto P(m)$$
    is a bijection from $(N,2N]$ onto $\mathcal G_N$.

    This states the restriction bijection directly in terms of the paper's defining uniqueness property.
    """)),
"SumPerm.goodRestrictions_ncard": (
    "There are exactly $N$ admissible restrictions", "Proposition 6.1(b), direct classification count",
    SUM + "\n\n" + md(r"""
    Let $\mathcal G_N$ be the set of restrictions $S\cap[2,2N]$ where $S\subseteq\mathbb{Z}_{>0}$ has exactly one sum-permutation on $[n]$ for every $n\ge1$. For every $N\ge1$,
    $$|\mathcal G_N|=N.$$

    This is the exact finite count for restrictions of sets satisfying the paper's main uniqueness condition.
    """)),
}


def source(paper_item: str, module: str, lines: list[int]) -> str:
    lean_path = module.replace(".", "/") + ".lean"
    start, end = lines
    return (
        f"{PAPER}, {paper_item}; paper: {BLOB}/papers/sum-permutation-classification/main.pdf; "
        f"Lean source: {BLOB}/{lean_path}#L{start}-L{end} (commit {COMMIT})."
    )


def main():
    plan = json.loads((HERE / "upload_plan.json").read_text())
    assert set(M) == {n["name"] for n in plan["nodes"]}, (set(M) ^ {n["name"] for n in plan["nodes"]})
    problems = []
    for node in plan["nodes"]:
        name = node["name"]
        title, item, statement = M[name]
        text = (WORKSPACE / node["theorem_file"]).read_text()
        marker = "theorem " + name
        assert text.count(marker) == 1
        cut = text.index(marker)
        preamble = text[:cut]
        formal = text[cut:].rstrip("\n")
        assert (preamble + formal + "\n") == text
        assert formal.endswith(":= by sorry")
        assert len(title) <= 200
        problems.append({
            "theorem_name": name,
            "theorem_title": title,
            "formal_statement": formal,
            "natural_language_statement": statement,
            "preamble": preamble,
            "source": source(item, node["module"], node["source_lines"]),
            "tags": TAGS,
            "env": ENV,
            "private": True,
        })
    definition_meta = {
        "Defs": (
            "Core sum-permutation and canonical-set definitions",
            "Definition 2.1 and Eqs. (1.1)–(1.3); supporting prefix-construction lemmas",
            "SumPerm/Defs.lean", 7, 217,
            md(r"""
            This bundle defines sum-permutations, unique sum-permutability, the dyadic uniqueness predicate, canonical sequences, canonical sets, and canonical prefixes. A canonical sequence starts at $2$ and each successor is either $2a_i-1$ or $2a_i$.

            It also includes the proved constructor lemmas needed by later definitions: the powers-of-two sequence is canonical, $\{2\}$ is a canonical prefix, and a canonical prefix can be extended by its next admissible value. These proofs are included so that no definition depends on a `sorry` stub.
            """)),
        "Reflection": (
            "Block-pasting permutation for the reflection recursion",
            "Lemma 3.1 and Theorem 3.2, reflection construction",
            "SumPerm/Reflection.lean", 5, 47,
            md(r"""
            This bundle defines the permutation obtained by using a given permutation on the lower block $[1,a-n-1]$ and the reflection $i\mapsto a-i$ on the upper block $[a-n,n]$. The hypotheses are $n<a\le2n$.

            It packages the forward map, inverse map, and both inverse identities required for the reflection recursion.
            """)),
        "TwoMatching": (
            "Fixed-point and transposition extensions of finite permutations",
            "Lemma 4.1, explicit second-matching constructions",
            "SumPerm/TwoMatching.lean", 5, 124,
            md(r"""
            This bundle defines two extensions of a finite permutation: one fixes the last point, and the other exchanges the final two points. They are the two constructions used when either $2n$ or $2n-1$ is added to a canonical prefix.

            Both extensions include their inverse functions and inverse-law proofs.
            """)),
        "Main": (
            "Sum matrices and canonical-prefix restriction maps",
            "Corollary 3.3 and Proposition 6.1",
            "SumPerm/Main.lean", 63, 302,
            md(r"""
            This bundle defines the integer sum-indicator matrix $A_n(S)$, the set of restrictions arising from canonical sets, and the selected canonical prefix $P(m)$. For $m\ge2$, existence of a canonical prefix with maximum $m$ is proved inside the bundle; outside that domain $P(m)=\varnothing$.

            The existence proof and its constructor dependencies are fully proved here so that the definition of $P(m)$ introduces no `sorryAx` dependency.
            """)),
    }
    definitions = []
    for entry in plan["definitions"]:
        short = entry["module"].rsplit(".", 1)[1]
        title, item, path, start, end, statement = definition_meta[short]
        # The API adds the module prefix Def_. Supplying it here would produce
        # Definitions.Def_Def_SumPerm_* instead of Definitions.Def_SumPerm_*.
        name = Path(entry["file"]).stem.removeprefix("Def_")
        definitions.append({
            "definition_name": name,
            "definition_title": title,
            "definition": (WORKSPACE / entry["file"]).read_text(),
            "natural_language_statement": statement,
            "source": source(item, path.replace("/", ".").removesuffix(".lean"), [start, end]),
            "tags": TAGS,
            "env": ENV,
            "private": True,
        })
    payload = {
        "status": "READY_FOR_PRIVATE_UPLOAD_NOT_PUBLIC",
        "source_repository": REPO,
        "source_branch": "paper-1-prove2me",
        "source_commit": COMMIT,
        "environment": ENV,
        "private": True,
        "definitions": definitions,
        "problems": problems,
        "solutions": [
            {
                "theorem_name": n["name"],
                "file": "prove2me_workspace/" + n["solution_file"],
                "node_dependencies": n["node_dependencies"],
            }
            for n in plan["nodes"]
        ],
    }
    (HERE / "upload_payloads.json").write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n")
    print(f"Wrote {len(definitions)} private definition payloads, {len(problems)} private problem payloads, and {len(plan['nodes'])} solution records")


if __name__ == "__main__":
    main()
