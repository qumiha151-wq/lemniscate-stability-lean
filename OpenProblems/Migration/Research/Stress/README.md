# How far can a closed elastic curve move?

[中文导读](README.zh.md) · [Eight-page note](Stress.tex) · [Theorem list](../../Migration/Stress/Theorem.lean) · [Audit record](verification.json)

Consider a smooth closed immersed plane curve evolving by free elastic flow on $[0,S]$. Write $F=k_{ss}+k^3/2$, $E=\frac12\int k^2\,ds$, $D=\int F^2\,ds$ and $M=\max |k|$. The normal velocity is $-F$. All integrals count multiplicity.

## Results

In [Displacement](../../Migration/Stress/Displacement.lean), for each $0<t\le S$ and each point of the later image, **Flow.outward** gives an initial point at distance $r$ with

$$r^3\le 16\,000\,000\,t E(0).$$

This is a one-sided bound from the later image to the initial image. It does not track any fixed label. **Flow.support** controls the advance in a unit direction. **Flow.migration_time** shows that a directional gap of at least $B L(0)$ between the images requires $B^3L(0)^4\le8\,000\,000\, S(2E(0)L(0))$ for $B\ge0$.

**Flow.inverse_cube** excludes a point $z$ throughout the interval under two conditions on $d(s)=|X(0,s)-z|$ alone and the initial curvature.

$$d(s)^4\ge1\,600\,000\,S\ \text{for all }s,\qquad 8\,000\,000\,S\int_{\Gamma_0}\frac{k^2}{d^3}\,ds\le1.$$

**Flow.curvature_bound** and **Flow.time_integral** give

$$M^6\le24ED,\qquad \left(\int_0^S M^2\,dt\right)^3\le12S^2(E(0)^2-E(S)^2).$$

No optimality of these constants is claimed.

## Geometric assumptions

[Flow](../../Migration/Stress/Flow.lean) records continuous derivative data, periodicity, arclength parametrization and the velocity at fixed fraction of a moving period. The compatible tangential component is free. [Conservation](../../Migration/Stress/Conservation.lean) and [Balance](../../Migration/Stress/Balance.lean) derive the energy law and the two weighted balances from the geometric equation. [Round.solution](../../Migration/Stress/Round.lean) realizes the hypotheses by an expanding circle of initial radius one and proves the corresponding equalities.

Global existence, conversion from arbitrary coordinates, and nonzero length penalties lie outside this check. Section 7 of the [companion research draft](../Simple/Simple.tex) applies the local test to two bent ends. The full nonlinear construction of that draft remains under review.

## Reproduction

From the Migration project, using its pinned Lean 4.33.1 and mathlib, run

```sh
python Research/Stress/verify_sources.py
lake exe cache get
lake build Migration.Stress.AxiomAudit
```

The [source checker](verify_sources.py) checks the sources, direct imports, reachable file set and project configuration. Lake checks the proofs. The recorded direct Lean run rebuilt all 21 modules in a fresh object directory with the mathlib cache and no warnings. The theorem list reports the dependencies of 51 principal declarations. The [namespace audit](../../Migration/Stress/AxiomAudit.lean) checks 596 declarations against `propext`, `Classical.choice` and `Quot.sound`. The estimates require no numerical trajectory or native decision procedure.

Run XeLaTeX twice on Stress.tex to typeset the note.
