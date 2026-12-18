# Analytic families of closed elastic similarities

[Proof](Families.tex) · [Chinese guide](README.zh.md) · [Main results](../../SolitonClassification/Families/Theorem.lean) · [Audit](verification.json)

For the classification question of [Miura and Wheeler, §1.2](https://arxiv.org/html/2404.12619v3#S1.SS2), we prove a decomposition with free real inputs. It applies at every energy and winding number and includes similarities with a rotational term.

* **Directed immersions.** A countable list of disjoint charts describes primitive classes up to arclength shift and direct plane similarity. A positive integer specifies the number of traversals. In Lean its predecessor is stored as a natural number.
* **Images.** Another countable list gives plane images up to all similarities, forgetting direction and traversal count. It includes self-intersecting curves.

For each label **every** point of its open unit cube gives an actual solution. The dimension is at most four and may be zero. The normalized Frenet data depend jointly analytically on the coordinates and arclength. There is an analytic readout of the coordinates from the normalized data, and the signed turning is constant for each label and fixed multiplicity. The existence proof does not compute which labels or dimensions occur. It allows a countable list of points only.

| Question | Lean proof |
| --- | --- |
| How are multiple roots handled? | [Compact root tests](../../SolitonClassification/Families/Universal.lean) |
| How are singular sets parametrized? | [Induction in the ambient dimension](../../SolitonClassification/Families/Induction.lean) |
| How do we remove the shorter periods? | [One middle-third test](../../SolitonClassification/Families/Period.lean) |
| How are the sign choices compared? | [Four witnesses](../../SolitonClassification/Families/Comparison.lean) |
| What happens along a family? | [Signed turning](../../SolitonClassification/Families/Turning.lean) and [countable exceptions](../../SolitonClassification/Families/Deformation.lean) |
| What are the final classifications? | [classification_by_families, parameters, representatives](../../SolitonClassification/Families/Theorem.lean) |

Up to similarity, at most countably many images fail to lie on an injective analytic deformation through inequivalent images with regular normalized data. A countable set meets all images up to analytic deformation.

## Verification

Use the pinned dependencies in the SolitonClassification project with Lean 4.33.1.

```sh
python Research/Families/verify_sources.py
lake build SolitonClassification.Families.Audit
lake env python Research/Families/kernel_replay.py
```

The project audit checked 3,965 declarations including 402 in this namespace. All 22 new modules compiled without warnings. Two older modules have warnings. Kernel replay checked 4,813 safe entries in 344 modules, with zero project axioms. The check repeated 12 duplicate theorem proofs under fresh names and skipped three compiler-generated recursive helpers. The full names and file hashes appear in the audit.
