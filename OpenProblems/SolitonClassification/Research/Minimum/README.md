# The first two bending levels of closed elastic similarities

[Proof](Minimum.tex) · [Chinese guide](README.zh.md) · [Main results](../../SolitonClassification/Minimum/Theorem.lean) · [Audit](verification.json)

For every closed unit speed profile of the free elastic flow let $U=L\int k^2\,ds$. Allow arbitrary signed turning, multiple traversal, translation, rotation, and dilation in the generator. Then

$$
\{U\text{ attained by a similarity profile}\}\cap(-\infty,36\pi]=\{4\pi^2,36\pi\}.
$$

The lower value characterizes the circle traversed once. The upper value characterizes a single Bernoulli lemniscate. At the upper value the rotation coefficient vanishes and the expansion center is the crossing. This gives a sharp attained minimum for nonconstant curvature. The two explicit witnesses are an arclength parametrization of $\sin t/(1+i\cos t)$ and the round unit circle. Higher levels remain outside this theorem.

The argument uses the [prior zero-turn theorem](../../SolitonClassification/Turning/Theorem.lean). For either orientation of one turn, the [closed tangent](../../SolitonClassification/Minimum/Frequency.lean) suppresses the first harmonic. A [force test](../../SolitonClassification/Minimum/Force.lean) cancels the third moment, then [two-sign inequalities](../../SolitonClassification/Minimum/Nash.lean) give rigidity up to $4\pi^2+74$. This part uses just a one-sided condition on the physical dissipation. For a Bernoulli lobe, [monotonicity and a moment recurrence](../../SolitonClassification/Minimum/Wallis.lean) determine the product of the two elliptic integrals from the elementary odd moments. The [arclength calculation](../../SolitonClassification/Minimum/Equality.lean) transports the identity to every scale and center.

## Verification


Use the pinned dependencies and Lean 4.33.1 from the SolitonClassification project.

```sh
python Research/Minimum/verify_sources.py
lake build SolitonClassification.Minimum.Audit
lake env python Research/Minimum/kernel_replay.py
```

The project audit checked 3,280 declarations including 204 in this namespace. The 12 new modules compiled without warnings. Independent Lean kernel replay checked 3,897 safe entries in the 165-module dependency graph with zero project axioms. One duplicate proof was rechecked under a fresh name. The compiler-generated helper `SolitonClassification.Rotating.taylorCoeff._unsafe_rec` in a dependency was skipped.
