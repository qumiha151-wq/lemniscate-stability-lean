# Two curvature excursions on a closed elastic expander

The scale is the root mean square curvature $R$. Write $m$ for signed mean curvature and $\eta=59/32768$. Every noncircular closed immersion satisfying the elastic similarity law has

$$
\min k<-\frac78\left(R+\eta(R-m)\right),\qquad
\max k>\frac78\left(R+\eta(R+m)\right).
$$

In particular $\operatorname{osc}k>7(1+\eta)R/4$. Translation, dilation, angular velocity, winding and repeated traversal are allowed. In the alternative case the theorem identifies the parametrized circle explicitly.

- [Integral.lean](../../SolitonClassification/Threshold/Integral.lean) proves a periodic inequality with a free reference scale. A cubic correction and two completed squares give the signed one-sided estimate.
- [Orbits.lean](../../SolitonClassification/Threshold/Orbits.lean) applies the estimate to the two moments of a periodic support orbit and then varies the reference scale.
- [Curves.lean](../../SolitonClassification/Threshold/Curves.lean) contains the geometric theorem `ClosedSimilarity.Threshold.closed_curve`.
- [Audit.lean](../../SolitonClassification/Threshold/Audit.lean) checks project axioms.

The theorem excludes part of the parameter space in [Miura and Wheeler, §1.2](https://arxiv.org/abs/2404.12619). It does not enumerate the remaining similarity classes. This project can be checked without the length-growth or migration projects.

## Reproduce the verification

From the `SolitonClassification/` project root, using Lean 4.33.1 and the pinned Mathlib revision, run

```sh
python Research/Threshold/verify_sources.py
lake build SolitonClassification.Threshold.Audit
lake env python Research/Threshold/kernel_replay.py
```

The first command checks the 28 reachable sources in dependency order and the build configuration. The second typechecks the modules and audits the loaded project declarations. The last command starts with Lean and the imported libraries only. It feeds the compiled project declarations in order to Lean's kernel replay. It checks duplicate theorem statements for compatibility and rechecks each additional proof with a fresh name.

The recorded run replayed 553 safe entries across 28 modules, with no project axioms. It rechecked 1 duplicate theorem proof. There were no unsafe or partial entries. The named proof audits allow only `propext`, `Classical.choice` and `Quot.sound`. The replay and audit counts differ because the audit counts declarations visible in the project namespaces.

[Verification record](verification.json) · [English proof](Excursions.tex) · [Chinese guide](Guide.zh.tex) · [中文说明](README.zh.md)
