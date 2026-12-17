# A sharp one-sided force bound from the signed turn

[Five-page proof](Turning.tex) · [中文导读](README.zh.md) · [Lean for closed curves](../../LengthGrowth/Turning/Evolution.lean) · [Audit log](verification.json)

Let $K=\int k\,ds$, $m=K/L\ne0$, $\sigma=\operatorname{sgn}m$ and $F_\lambda=k_{ss}+k^3/2-\lambda k$. For $2\lambda\le m^2$,

$$
\int(\sigma F_\lambda)_+\,ds\ge L|m|(m^2/2-\lambda)+\frac{|m|^3}{2}\int\frac{(k-m)^2}{k^2+m^2}\,ds.
$$

The coefficient of the first term is sharp. After dropping the last term, equality holds exactly at constant curvature. The proof uses a linear primitive and an angular one. Keeping the smaller absolute value controls the force coefficient on both closed regions. The comparison proof allows infinitely many switches.

For free flow set $R=1+L^{-1}\int(k-m)^2/(k^2+m^2)\,ds$. Then $1\le R\le3$, and $R=1$ exactly when $k$ is constant. In particular
$\int|F_0|\,ds\ge |K|^3R/(2L^2)$ and $D=\int F_0^2\,ds\ge C=K^6R^2/(4L^5)$.
The time budget $\int_a^\infty C(t)\,dt\le E(a)$ holds for every global smooth normal free flow with $K\ne0$. Optimizing the shifted square estimate yields
$L'\ge Lm^4R/2-\sqrt{(2E-Lm^2)(D-C)}$ and a two-time inequality.
These results concern nonzero turn. The logarithmic excess length example in the length problem has zero turn.

## Files and verification

| Lean file | Results |
| --- | --- |
| [Calibration](../../LengthGrowth/Turning/Calibration.lean) | Scalar periodic jets in any regular parameter. Comparison on a closed cover, the choice of branch, the two derivative inequalities. |
| [Estimate](../../LengthGrowth/Turning/Estimate.lean) | One-sided and oriented inequalities, control for a loss with a supporting line, quantitative square and free bounds. |
| [Evolution](../../LengthGrowth/Turning/Evolution.lean) | Actual material immersion, global time budget, interval rigidity, instantaneous and integrated length bounds. |
| [Audit](../../LengthGrowth/Turning/Audit.lean) | Axiom whitelist for the project declarations on this import path. |

The Lean application starts from the derivatives of the position curve, with positive material density. It uses the existing energy, length and signed-turn identities. No numerical approximation of a trajectory is involved. The scalar proof accepts matching endpoint values for curvature and its first arclength derivative, with jets defined globally. The convex result takes a supporting line as data. The square specialization is fully formalized.

From the LengthGrowth package directory, with the pinned Lean and Mathlib versions and Python 3 available, run

~~~text
python Research/Turning/verify_sources.py
lake build LengthGrowth.Turning.Audit
lake env python Research/Turning/kernel_replay.py
~~~

The hash check verifies the source list and configuration. The replay loads the non-project dependencies and rechecks the project modules in dependency order using Lean.Environment.replay. The script checks any duplicate theorem statement for agreement and replays the additional proof under a fresh name. The local run covered 105 modules with 1,366 safe entries, zero project axioms and no unsafe or partial entries. Five automatically generated equation theorems had previously used names. The [report](verification.json) records their individual rechecks.
