# Circular asymptotics and two-sided excursions

Theorems for a smooth all-time normal free elastic flow of a closed planar immersion. Use $K=2\pi n$ for signed turn, $E=\tfrac12\int k^2\,ds$, $U=2EL$ and $r=\sqrt U/L$. Define $B_n=K^2+8\pi+12\sqrt{1+16n^2}$.

[Theorem.lean](../../LengthGrowth/Threshold/Theorem.lean) proves six equivalent criteria. They include $U\to K^2$, one late or initial slice with $n\ne0$ and $U\le B_n$, a strict energy bound $\limsup 32tE^4<B_n^2$ at nonzero winding, and eventual satisfaction of at least one of $\min k\ge-7r/8$ or $\max k\le 7r/8$. The chosen side may vary with time.

On this branch $L^4/t\to2K^4$, $L^5\int F^2\,ds\to K^6/4$, $Lk\to K$ and $L^2k_s\to0$ uniformly in space for the last two quantities. Positions satisfy $|X(t,u)|^4/t\to2$ uniformly in the material label, relative to a fixed origin. The proof also controls the integrated squared errors in normal velocity and the second derivative of curvature.

On the other branch the times when **both** thresholds are strictly exceeded have positive lower density in $d\tau=r^4dt$. The lower bound is $59/8251$ at zero turn. This concerns the actual weighted integral over the set of excursion times.

| Argument | Source |
| --- | --- |
| A one-sided inequality for a periodic function | [Integral](../../LengthGrowth/Threshold/Integral.lean) |
| Scale comparisons and the length coefficient | [Balance](../../LengthGrowth/Threshold/Balance.lean), [Length](../../LengthGrowth/Threshold/Length.lean) |
| Point and tangent estimates | [Comparison](../../LengthGrowth/Threshold/Comparison.lean) |
| A real-variable differentiation theorem and the force limit | [Density](../../LengthGrowth/Threshold/Density.lean) |
| Uniform curvature and gradient | [Curvature](../../LengthGrowth/Threshold/Curvature.lean) |
| Sharp transfer from energy to the product | [Energy](../../LengthGrowth/Threshold/Energy.lean) |
| Measure and frequency of two-sided excursions | [Excursions](../../LengthGrowth/Threshold/Excursions.lean) |
| First moment of signed curvature and location | [Moment](../../LengthGrowth/Threshold/Moment.lean), [Center](../../LengthGrowth/Threshold/Center.lean) |

The threshold for one slice uses [the earlier nonzero-turn estimate](../../LengthGrowth/ActualFlow/NashSharp.lean). No numerical trajectory is required. The alternative does not classify all possible asymptotes off the circular branch.

## Reproduce the verification

From the `LengthGrowth/` project root, using Lean 4.33.1 and the pinned Mathlib revision, run

```sh
python Research/Threshold/verify_sources.py
lake build LengthGrowth.Threshold.Audit
lake env python Research/Threshold/kernel_replay.py
```

The first command checks the 182 reachable sources in dependency order and the build configuration. The second typechecks the modules and audits the loaded project declarations. The last command starts with Lean and the imported libraries only. It feeds the compiled project declarations in order to Lean's kernel replay. It checks duplicate theorem statements for compatibility and rechecks each additional proof with a fresh name.

The recorded run replayed 2481 safe entries across 182 modules, with no project axioms. It rechecked 12 duplicate theorem proofs. One compiler-only helper `LengthGrowth.ActualFlow.largerBandAction._unsafe_rec`, generated for an older recursive definition, is excluded before replay. Any different unsafe or partial entry is rejected. The safe logical definition and all theorem proofs are replayed. The named proof audits allow only `propext`, `Classical.choice` and `Quot.sound`. The replay and audit counts differ because the audit counts declarations visible in the project namespaces.

[Verification record](verification.json) · [English proof](Roundness.tex) · [Chinese guide](Guide.zh.tex) · [中文说明](README.zh.md)
