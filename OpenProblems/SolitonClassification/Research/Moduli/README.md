# Energy levels of closed elastic similarities

[English proof](Moduli.tex) · [中文导读](README.zh.md) · [Lean theorems](../../SolitonClassification/Moduli/Theorem.lean) · [Verification](verification.json)

For the classification question in [Miura and Wheeler, §1.2](https://arxiv.org/html/2404.12619v3#S1.SS2), put $U=L\int_0^L k^2\,ds$. Use the dilation-one normalization for length. All winding numbers, self-intersections and rotational parts are allowed.

* One countable disjoint list for each of the three equivalences works at every bound. Only finitely many labels meet a bounded energy or length range. The three lists distinguish directed traversals, primitive directed curves and plane images modulo all similarities.
* At prescribed $U$ or prescribed normalized $L$, each space has a finite partition into analytic charts of dimension at most **three**. At fixed energy the countable case is finite. Except for finitely many image classes, each image lies on an injective regular analytic family of inequivalent images at that same energy. For images use the primitive canonical representative.
* In the directed problem with arbitrary traversal count, the set of attained energies below any finite bound, inclusive, is a finite union of compact intervals. Points are allowed. This does not assert the existence of any interval of positive length, or determine the labels, dimensions or number of high-energy classes.

## Proof

1. The [periodic square identity](../../SolitonClassification/Moduli/Integral.lean) and its [equality case](../../SolitonClassification/Moduli/Rigidity.lean) control length by energy. Analyticity of parameter integrals uses the same operator substitution as [real preparation](../../SolitonClassification/Preparation/Weierstrass.lean).
2. [Compactness](../../SolitonClassification/Moduli/Classes.lean) allows a limiting return to lose its canonical marking. The corresponding closed curve still attains the limiting energy.
3. [Analytic continuation](../../SolitonClassification/Moduli/Continuation.lean) on the implicit level graph excludes patches that close identically. [Observable.drop](../../SolitonClassification/Moduli/Levels.lean) turns this obstruction into a dimension bound.

## Verification

Use the pinned SolitonClassification project with Lean 4.33.1.

```sh
python Research/Moduli/verify_sources.py
lake build SolitonClassification.Moduli.Audit
lake env python Research/Moduli/kernel_replay.py
```

The audit covers 4,857 declarations including 891 in the shared Preparation namespace. The 11 new modules compiled without warnings. Two older modules have warnings. The kernel replay checked 5,707 safe entries over 394 modules and found zero project axioms. Twelve duplicate proofs were rechecked under fresh names. Four compiler-generated recursive helpers were skipped. The audit records their names, source hashes and imports.
