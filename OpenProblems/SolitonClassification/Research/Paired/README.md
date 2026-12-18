# Rigidity of closed elastic similarities with two turning arcs

[Proof and algebraic appendix](Paired.tex) · [Chinese guide](README.zh.md) · [Curve theorem](../../SolitonClassification/Paired/Theorem.lean) · [Audit](verification.json)

Let a closed arclength immersion satisfy the free elastic similarity equation, allowing translation, dilation and rotation. Suppose its signed turn is zero and $L\int k^2\,ds\le36\pi$. If the period splits into one arc with nonnegative curvature and one with nonpositive curvature, the curve is a once-covered Bernoulli lemniscate. Both turning intervals have length $L/2$, the center is attained at both ends, and the angular coefficient vanishes.

The new ingredients are a [modified determinant](../../SolitonClassification/Paired/Gauge.lean) for the rotating equation and a [common angular integral](../../SolitonClassification/Paired/Weights.lean) measuring the relative arc weights. The [paired-arc theorem](../../SolitonClassification/Paired/Rigidity.lean) uses free endpoint supports and matching across the two arcs. The physical identification then uses [centered rigidity](../../SolitonClassification/Endpoint/Theorem.lean). No numerical orbit is needed. Further changes of sign and larger bending are outside this theorem.

## Verification

Use the pinned dependencies and Lean 4.33.1 from the SolitonClassification project.

```sh
python Research/Paired/verify_sources.py
lake build SolitonClassification.Paired.Audit
lake env python Research/Paired/kernel_replay.py
```

The project audit checked 2,421 declarations including 581 in this namespace. The 20 new modules compiled without warnings. Independent Lean kernel replay checked 3,029 safe entries in the 128-module dependency graph with zero project axioms. One duplicate proof was rechecked under a fresh name. The compiler-generated helper `SolitonClassification.Rotating.taylorCoeff._unsafe_rec` in a dependency was skipped.
