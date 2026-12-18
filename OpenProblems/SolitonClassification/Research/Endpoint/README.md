# An endpoint test for returning similarity arcs

[中文](README.zh.md) · [Nine-page proof](Endpoint.tex) · [Return theorem](../../SolitonClassification/Endpoint/Profiles.lean) · [Multiplicity one](../../SolitonClassification/Endpoint/Theorem.lean) · [Verification record](verification.json)

Consider a closed plane profile of free elastic flow satisfying $k''+k^3/2=-\lambda(\gamma-O)\cdot N$ in arclength. A marked visit means $k=0$ and $\gamma=O$. The result allows translations of the center, both orientations, and arbitrary dilation scale.

**Return theorem.** If the total absolute curvature $T$ between two marked visits satisfies

$$15/8\le (T/\pi)^2\le12/5,$$

then $T=3\pi/2$ and the entire closed profile is a Bernoulli lemniscate up to similarity and covering. There is no energy assumption on this arc. An interior curvature zero would consume more than $\pi$ at each end, so no sign of the curvature needs to be assumed.

**One marked visit.** If $L\int_0^L k^2\,ds\le36\pi$, that one visit identifies the once-covered lemniscate. The same conclusion follows when half of the total absolute curvature is in the window. The formal conclusion gives the position formula on the actual arclength curve, the exact scale and period, and the total absolute curvature $3\pi$.

This resolves the centered pure dilation step of the low-bending argument. The hypotheses do not follow from the definition of a general closed similarity profile.

## Proof map

- [Arc](../../SolitonClassification/Endpoint/Arc.lean) writes two pairs of errors as forced rotations with the same angular velocity. [Determinant](../../SolitonClassification/Endpoint/Determinant.lean) cancels their rotating parts and completes a square.
- [Green](../../SolitonClassification/Endpoint/Green.lean) bounds the error simultaneously from both ends. Only the comparison curvature enters the denominator. [Closure](../../SolitonClassification/Endpoint/Closure.lean) controls arclength without a length or energy cap.
- [Boundary](../../SolitonClassification/Endpoint/Boundary.lean) tests a single boundary jump against a zero-mean Cartesian projection. This forces the exact turn. There is no half-arc contraction or shooting computation.
- [Bernstein](../../SolitonClassification/Endpoint/Bernstein.lean) verifies four polynomial identities and rational coefficient bounds for the two residuals on two rectangles. [Residuals](../../SolitonClassification/Endpoint/Residuals.lean) includes the square-root correction. There is no grid of approximate trajectories.
- [Window](../../SolitonClassification/Endpoint/Window.lean) and [Scaling](../../SolitonClassification/Endpoint/Scaling.lean) remove the sign and scale choices. The one-visit argument also uses the established [turn estimate](../../SolitonClassification/TurnBandGeometry.lean) and [exact-turn recognition](../../SolitonClassification/ExactTurnPhysical.lean).

## Verification

From the SolitonClassification project with its pinned Lean 4.33.1 and Mathlib dependencies, run

```sh
python Research/Endpoint/verify_sources.py
lake build SolitonClassification.Endpoint.Audit
lake env python Research/Endpoint/kernel_replay.py
```

The independent replay checked 2,446 safe entries in 109 project modules. It skipped the existing compiler-generated recursion helper `SolitonClassification.Rotating.taylorCoeff._unsafe_rec` and checked a duplicate proof under a fresh name. The audit of 1,838 declarations, including 894 in this namespace, found only propext, Classical.choice and Quot.sound. The 16 new modules compile without warnings.
