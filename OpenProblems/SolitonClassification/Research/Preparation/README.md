# Finite charts for closed elastic similarities

[English proof](Preparation.tex) · [中文说明](README.zh.md) · [Main theorem](../../SolitonClassification/Preparation/Theorem.lean) · [Audit](verification.json)

This extends the [global analytic families](../../SolitonClassification/Families/Theorem.lean) for the classification question of [Miura and Wheeler, §1.2](https://arxiv.org/html/2404.12619v3#S1.SS2). Normalize the dilation rate to one. For **every real length bound** the following three spaces of normalized data are each a **finite disjoint union** of analytic charts of dimensions zero through four.

* Directed classes including multiple traversals.
* Primitive directed classes.
* Plane images up to all similarities, using the primitive length.

Each chart has a whole open unit cube of admissible inputs and a locally analytic inverse on its image. Dimension zero gives a point. The label set and dimensions can depend on the length bound. The conclusion is existential and does not determine the number of solutions, decide whether positive-dimensional families occur, or enumerate high-energy shapes.

## Reading the proof

| Ingredient | Lean source |
| --- | --- |
| Real analytic preparation via matrix substitution | [Weierstrass](../../SolitonClassification/Preparation/Weierstrass.lean) |
| Common roots and isolation using Rolle's theorem | [Branches](../../SolitonClassification/Preparation/Branches.lean) and [Isolation](../../SolitonClassification/Preparation/Isolation.lean) |
| Analytic tests restricted to roots | [Restriction](../../SolitonClassification/Preparation/Restriction.lean) |
| Compact quantification over a nonflat analytic fibre | [Projection](../../SolitonClassification/Preparation/Projection.lean) |
| Finite disjoint decomposition of bounded sets | [Adapted](../../SolitonClassification/Preparation/Adapted.lean) |
| Length bounds and separation of circles | [Limits](../../SolitonClassification/Preparation/Limits.lean) |
| Primitive periods and comparison of the four signs | [Selectors](../../SolitonClassification/Preparation/Selectors.lean) |

## Verification

Use the pinned SolitonClassification project with Lean 4.33.1.

```sh
python Research/Preparation/verify_sources.py
lake build SolitonClassification.Preparation.Audit
lake env python Research/Preparation/kernel_replay.py
```

The audit covers 4,641 declarations including 675 in the Preparation namespace. The 41 new modules compiled without warnings. Two older modules have warnings. The kernel replay checked 5,491 safe entries over 384 modules and found zero project axioms. Twelve duplicate proofs were rechecked under fresh names. Four compiler-generated recursive helpers were skipped. The audit records their names, source hashes and imports.
