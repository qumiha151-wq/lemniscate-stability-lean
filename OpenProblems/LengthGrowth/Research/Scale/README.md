# Energy decay and length growth for free elastic flow

[中文导读](README.zh.md) · [Research note](Scale.tex) · [Lean statements](../../LengthGrowth/Scale/Theorem.lean) · [Verification record](verification.json)

Consider a smooth immersed closed curve in a real Hilbert space. Write $T=X_s$, $K=T_s$, $e=|K|^2/2$, $E=\int e\,ds$ and $L=\int 1\,ds$. In fixed periodic labels the equation is

$$
X_t=v_0T-\partial_s(K_s+3eT).
$$

The label speed may be any positive function consistent with the parametrization. The scalar $v_0$ permits tangential reparametrization. For some universal $0<\beta<1/4$ and $C>0$, set $H_0=L(0)^\beta E(0)$. On every interval of smooth existence $[0,S]$, with $S>0$,

$$
\max_{0\le t\le S} L(t)\le 2L(0)+CH_0 S^{(2-\beta)/4},
\qquad E(S)\le CH_0^{3/(3-\beta)} S^{-\beta/(6-2\beta)} .
$$

In particular, for a global smooth solution the energy tends to zero, the length diverges and $L(t)/\sqrt{t}\to0$. For every $R$, at all sufficiently late times, **every** ball of radius $R$ misses at least one point of the curve. Taking its center on the curve shows that the diameter tends to infinity. This statement allows the center to move. It gives no conclusion about the centroid or about migration across a line.

## Proof

1. The [averaged tangent and bending moment](../../LengthGrowth/Scale/Observation.lean) recover the locally constant part of the elastic stress. The [corrected energy](../../LengthGrowth/Scale/Forms.lean) cancels the term linear in its time derivative. A second cancellation comes from [skew symmetry](../../LengthGrowth/Scale/Alternating.lean).
2. The [moving-period identity](../../LengthGrowth/Scale/Budget.lean) and the [comparison across radii](../../LengthGrowth/Scale/Comparison.lean) control a weighted sum of energy and accumulated dissipation. Taking a [maximum over smaller radii](../../LengthGrowth/Scale/Radii.lean) yields a power gain.
3. Vary radius and time separately to recover [length](../../LengthGrowth/Scale/Power.lean). The [peak curvature bound](../../LengthGrowth/Scale/Peak.lean) converts the same gain into energy decay.
4. [Solution.lift](../../LengthGrowth/Scale/Solution.lean) starts from a period-one parametrization and constructs the moving arclength coordinate. [Intrinsic estimates and limits](../../LengthGrowth/Scale/Intrinsic.lean) use length computed from the original position map. The [expanding circle](../../LengthGrowth/Scale/Circle.lean) verifies these hypotheses and both exact formulas.

The estimates assume smooth existence over the stated time interval. They require no small energy, embeddedness or rotation index restriction. They do not determine the optimal exponents. The [rotating front example](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/research/remaining-open-problems/OpenProblems/LengthGrowth/LengthGrowth/ActualFlow/SmoothOutcome.lean) answers the separate existence question of [Miura and Wheeler, §1.2](https://arxiv.org/pdf/2404.12619v3#page=4). No part of that construction is imported here.

## Verification

Run from the length project root with the pinned Lean 4.33.1 and Mathlib dependencies.

```sh
python Research/Scale/verify_sources.py
lake build LengthGrowth.Scale.AxiomAudit
```

The Python script compares source hashes, the import graph and configuration. The Lean build checks the proof. [AxiomAudit](../../LengthGrowth/Scale/AxiomAudit.lean) checked 1,362 declarations in the namespace. The entry file reports the dependencies of 43 selected results. Only `propext`, `Classical.choice` and `Quot.sound` occur. The recorded run used the Lean compiler directly with cached dependencies and no existing project objects. All 39 modules passed without warnings. The short analytic argument requires no numerical trajectory or native proof procedure. The English and Chinese texts are research drafts.
