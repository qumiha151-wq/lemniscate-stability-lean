# Finite sampling of closed elastic solitons

[Proof](Contact.tex) · [中文导读](README.zh.md) · [Theorem](../../SolitonClassification/Contact/Theorem.lean) · [Build record](verification.json)

For distinct closed self-similar free elastic images of normalized traversal lengths $L,M$, we prove

$$
\#(S\cap T) \le 13(\lfloor16 L^2\rfloor+1)(\lfloor16 M^2\rfloor+1).
$$

The lengths refer to dilation one. Placements allow arbitrary similarities including reflections. The same bound controls ordered pairs of unequal labels at a common position on a primitive period, taking $M=L$. Repeated traversals of one branch are excluded. In a class with normalized length bounded by $A$, any sample larger than the bound at $(A,A)$ determines the image. Add two observations per arbitrary outlier if the other points are exact.

## What to read

* The shorter argument uses a polynomial observation theorem in [Observation](../../SolitonClassification/Contact/Observation.lean). It proves the uniform quartic order via [Cover](../../SolitonClassification/Contact/Cover.lean).
* The explicit result uses a [linear disconjugacy lemma](../../SolitonClassification/Contact/Rolle.lean), a [polynomial identity](../../SolitonClassification/Contact/Identity.lean) and [thirteen equations](../../SolitonClassification/Contact/Thirteen.lean). The proof allows either orientation and arbitrarily small relative scale. The universal constants appear in [Global](../../SolitonClassification/Contact/Global.lean).
* [Theorem](../../SolitonClassification/Contact/Theorem.lean) states `finite_identification` and `unique_with_outliers`. They supplement the [classification by a return condition](../../SolitonClassification/ArcConclusion.lean). Finding or enumerating every root of that condition is outside the statement. No optimality of the constants is claimed.

## Reproduce the formal argument

From the root of the **SolitonClassification** project, using the pinned toolchain and dependencies, run

```text
lake exe cache get
lake build SolitonClassification.Contact.AxiomAudit
```

The cache download is optional. The audit imports the final theorem. It checks the transitive axiom dependencies of all declarations under `ClosedSimilarity.ShapeMoments.Contact`. All 812 declarations passed with only `propext`, `Classical.choice` and `Quot.sound` allowed. The twenty printed theorem checks are included in the record. No native decision procedure or stored integration is used.

The independent local build used Lean 4.33.1 with an empty project object directory and cached upstream dependencies. It compiled all 345 reachable project modules, including 23 under `Contact`. The build record distinguishes warnings on older sources from the new modules. To check the contents without compiling, run

```text
python Research/Contact/verify_sources.py
```

This compares line-ending-normalized hashes, checks direct project imports, and rejects missing modules. A source comparison is separate from Lean's proof verification. This target does not involve any other open-problem project.
