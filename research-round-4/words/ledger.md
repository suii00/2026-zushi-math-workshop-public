1. OPEN [goal]: Prove the strict seven-run bound for literal distinct binary abelian squares in Lean. — README.md
2. OPEN: Count de-duplicated endpoint families across all three-to-seven-run windows and certify global arithmetic bound in the Lean kernel. — seven_runs.py
3. PROVED: The midpoint equations and the bijections counting each parity interval and endpoint diagonal hold over arbitrary run lengths. — WindowCounts.lean
4. CHECK #3 [lean]: PASS Lean 4.35.0 compiled all eight WindowCounts lemmas with standard axioms only. — results.txt
5. PROVED: Positive run-length descriptors of words of either given starting color are injective, their first color can be recovered, and endpoint trimming selects actual factors. — RunFactors.lean
6. PROVED [case]: All 128 literal words with each run length in {1,2} satisfy the strict seven-run bound by kernel reduction. — LiteralSquares.lean
7. PROVED [case]: For all positive a and b, the seven-run word with lengths a,b,a,b,a,b,a has at least a+b distinct ordinary square factors, hence strictly more than floor(n/4) abelian squares. — RepeatedRuns.lean
8. CHECK #7 [lean]: PASS Lean 4.35.0 built the full literal-word count for this two-parameter family without a length cap. — results.txt
9. PROVED [case]: All 1944 parity-minimal representatives in 64 monotone order branches and arbitrarily many corresponding suffix increments satisfy the selected arithmetic inequalities. — PatternBounds.lean
10. CHECK #9 [lean]: PASS Checked all 64 boolean proof certificates and unrestricted generated increments in the kernel, plus a separate symbolic comparison with the short window count. — results.txt
