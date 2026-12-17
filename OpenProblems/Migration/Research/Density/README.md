# A sharp logarithmic estimate at two turns

[Proof in XeLaTeX](Density.tex) · [中文导读](README.zh.md) · [Lean theorem index](../../Migration/Density/Theorem.lean)

The shifted height and material flux system on a thin ellipse has a unique periodic solution for arbitrary continuous reflection-compatible data. For all real temporal frequencies and all positive aspect ratios up to $1/200000000$, the weighted norm of the inverse is bounded by $C(1+\log(3/d))$. At frequency zero one explicit continuous datum already forces a norm larger than $\log(1/d)/16$. The statement and the norm are on pages 2 and 3 of the paper.

## The main theorems

All names are in `MigrationGeometry.Density`.

- [Equations](../../Migration/Density/Equations.lean) specifies the system, including the continuous quotient formulation at the turns. The continuity hypothesis on the quotient enters through the periodic solution class.
- [Phase.uniform_resolvent](../../Migration/Density/Resolvent.lean) gives the full pointwise estimate.
- [Chart.bounded_inverse](../../Migration/Density/Inverse.lean) includes existence, parity, uniqueness even before parity is imposed on the solution, and the estimate for every valid input bound.
- [Sharp.optimal](../../Migration/Density/Sharp.lean) gives the lower example, including existence and uniqueness.
- [Comparison](../../Migration/Density/Comparison.lean) and [Envelope](../../Migration/Density/Envelope.lean) contain the two-extrema principle for general scalar equations. [Cubic](../../Migration/Density/Cubic.lean) removes the singular quotient by an integral.

The audit also includes independent geometric transfer and whole-line uniqueness lemmas. The proof of the uniform estimate works directly on the circle.

## Reproduce

Use the Migration project root, the directory containing `lakefile.lean`. With a Lean toolchain manager and the pinned dependencies available, run

```sh
python Research/Density/verify_sources.py
lake exe cache get
lake build Migration.Density.AxiomAudit
```

The [source checker](verify_sources.py) verifies the text hashes, direct project imports, reachable files and build configuration recorded in [verification.json](verification.json). The last command checks the proofs. To typeset the paper, run XeLaTeX twice on `Density.tex`.

The recorded check compiled all 28 modules with Lean 4.33.1 into a fresh project object directory, using a prebuilt mathlib dependency cache. The 33 named results passed the axiom checks. [AxiomAudit](../../Migration/Density/AxiomAudit.lean) also checked 853 declarations in this development for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. There were no warnings or errors.

## Scope

The Lean theorem starts at equation (2). The chart derivation and the last parameter differentiation argument are analytic context. The nonlinear construction and the realization in fourth-order elastic flow require separate proofs. The earlier computer-assisted fourth-order migration example is independent of this argument.
