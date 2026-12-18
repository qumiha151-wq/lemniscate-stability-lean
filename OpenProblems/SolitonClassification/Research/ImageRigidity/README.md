# A closed similarity profile is determined near the Bernoulli image

[中文说明](README.zh.md) · [Proof](ImageRigidity.tex) · [Lean theorem](../../SolitonClassification/ImageRigidity/Theorem.lean) · [Verification record](verification.json)

This is a result about the [classification question of Miura and Wheeler](https://arxiv.org/html/2404.12619v3#S1.SS2) for closed plane curves under free elastic flow. Center the similarities at the origin and rescale so that the dilation rate is $15/8$. Let $b$ be the ratio of rotation rate to dilation rate.

There exist positive $\varepsilon,\delta$ such that the following conditions on any closed normalized profile are equivalent.

1. After a single rotation, each point is within Euclidean distance $\varepsilon$ of some point of the standard Bernoulli lemniscate.
2. After a single rotation the entire curve satisfies $|(x^2+y^2)^2-2(x^2-y^2)|\le\delta$.
3. Up to a constant rotation, arclength shift and repetition the solution is Bernoulli.

Each implies $b=0$. There are no input bounds on curvature, period, rotation or degree. No matching of parameter values, branches or even a reverse inclusion is needed. The tolerances are existential. This is an isolation result near a particular image. The full moduli space away from that image is outside the theorem.

## How the argument works

The [support classification](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/research/remaining-open-problems/OpenProblems/SolitonClassification/Research/HillReturn/README.md) allowed infinitely many closed shapes in a neighborhood of the support orbit. The new result recovers the support information from position alone and rules out large primitive periods.

| Lean module | Step |
| --- | --- |
| [Current](../../SolitonClassification/ImageRigidity/Current.lean) | A current controls tangent and radial drift on a short arc. A thin quartic neighborhood bounds rotation. |
| [Stress](../../SolitonClassification/ImageRigidity/Stress.lean) | Two maxima bound curvature and its derivative independently of the period. |
| [Limit](../../SolitonClassification/ImageRigidity/Limit.lean) | A general differentiation rule on the limit set of path families with bounded speed. |
| [Contact](../../SolitonClassification/ImageRigidity/Contact.lean) | The quartic and its derivatives recover the support data, including at the crossing. |
| [Period](../../SolitonClassification/ImageRigidity/Period.lean) | A maximum of $x^2+2y^2$ implies closure in at most two pairs. |
| [Theorem](../../SolitonClassification/ImageRigidity/Theorem.lean) | Reference parametrization, rotations and both equivalences. |
| [Audit](../../SolitonClassification/ImageRigidity/Audit.lean) | Allowed-axiom check on all project dependencies. |

The general compact-set comment on page 3 of the proof is supplementary. The formal statement there treats the quartic. The number $10^{-6}$ gives a coarse rotation bound only.

## Reproduce

From the SolitonClassification project directory run

```sh
lake exe cache get
lake build SolitonClassification.ImageRigidity.Audit
python Research/ImageRigidity/verify_sources.py
lake env python Research/ImageRigidity/kernel_replay.py
```

Lean 4.33.1 checked seven new modules and nine project dependencies. The audit covered 1,431 declarations, including 268 in the new namespace. Independent kernel replay passed for 1,433 safe entries. It skipped one compiler-generated unsafe recursor from the earlier series construction. The only allowed axioms are propositional extensionality, classical choice and quotient soundness. The TeX files compile with XeLaTeX.
