# Curvature zeros and low-energy elastic similarities

[English proof](Turning.tex) · [Chinese guide](README.zh.md) · [Main theorem](../../SolitonClassification/Turning/Theorem.lean) · [Audit](verification.json)

For a smooth closed plane immersion of zero signed turn and $U=L\int k^2\,ds\le36\pi$, a free elastic similarity must be a once-covered Bernoulli lemniscate. The similarity generator allows dilation, rotation and translation. Its angular coefficient vanishes. Both curvature zeros occur at the center and split the arclength period equally. This removes the sign hypothesis in the [paired-arc criterion](../../SolitonClassification/Paired/Theorem.lean).

The proof also gives a result for an arbitrary closed curve in that energy and turning class. Set $F=k_{ss}+k^3/2$ and

$$
 \mathcal D=L^4\left(2L\int F^2\,ds-\int k^2\,ds\int kF\,ds\right).
$$

If $\mathcal D\le390$, the curvature has exactly two zeros per period, with $(L/(2\pi))^2|k_s|>1/100$ at both. The [flow corollary](../../SolitonClassification/Turning/Flow.lean) assumes the two physical rate identities at a single time. The [stress identities](../../SolitonClassification/Turning/Balance.lean) give $\mathcal D=0$ for every similarity. Larger energies are outside this theorem.

Closure yields a [quantitative first-harmonic estimate](../../SolitonClassification/Turning/Locking.lean) with an [explicit comparison](../../SolitonClassification/Turning/Tracking.lean). Two [polynomial weights](../../SolitonClassification/Turning/Kernels.lean) then give pointwise control. The key step is [transversality](../../SolitonClassification/Turning/Transverse.lean). No symmetry assumption or interval integration of a trajectory is required.

## Verification

Use the pinned dependencies and Lean 4.33.1 from the SolitonClassification project.

```sh
python Research/Turning/verify_sources.py
lake build SolitonClassification.Turning.Audit
lake env python Research/Turning/kernel_replay.py
```

The project audit checked 3,073 declarations including 652 in this namespace. The 27 new modules compiled without warnings. Independent Lean kernel replay checked 3,690 safe entries in the 154-module dependency graph with zero project axioms. One duplicate proof was rechecked under a fresh name. The compiler-generated helper `SolitonClassification.Rotating.taylorCoeff._unsafe_rec` in a dependency was skipped.
