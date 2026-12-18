# Classification near the Bernoulli orbit

[Chinese guide](README.zh.md) · [Twelve-page proof](HillReturn.tex) · [Main theorem](../../SolitonClassification/HillReturn/Theorem.lean) · [Verification record](verification.json)

Part of the [similarity question of Miura and Wheeler, §1.2](https://arxiv.org/html/2404.12619v3#S1.SS2). The result is local in support space and uniform in the number of covers. The project does not claim a list of all closed profiles elsewhere.

## Result

Fix unit speed, center the similarities and normalize the dilation rate to $15/8$. Set $u=\sqrt2 k/3$, $v=u_s$. On the entire arclength line suppose that each of

$$
X\cdot N/\sqrt2+u^3,\qquad X\cdot T/2-uv,\qquad v^2+u^4/2-1/2
$$

has absolute value less than a sufficiently small $\eta$. Only the Frenet relations and the normal similarity equation are needed besides this condition. Then the angular velocity vanishes. Successive half oscillations are reflections. The total tangent turn $\alpha$ per pair determines the profile up to an arclength shift and a fixed rotation. Every sufficiently small real $\alpha$ occurs uniquely with a fixed initial frame. Zero gives Bernoulli.

The curve closes precisely when $\alpha/(2\pi)$ is rational. A reduced denominator $n$ gives the minimal period of $n$ pairs. For any closing length $L$, either the profile is Bernoulli up to rotation, shift and repetition, or $\eta L\ge 8\pi/(15\sqrt2)$. The proof establishes existence of a neighborhood. It does not assign a numerical radius.

## Why the sign is enough

A symmetric square of a Hill equation replaces the interval integration in the earlier [return calculation](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/research/remaining-open-problems/OpenProblems/SolitonClassification/Research/BernoulliReturnClassification/BernoulliLocalClassification.md). Sturm comparison with the oscillator and its derivative separates the two square modes. A mixed product gives a positive integral. This integral detects both the drift from rotation and the variation of the turning angle. Comparing an arc with its reflected predecessor eliminates the drift on every bounded two-sided sequence.

| Lean module | Main step |
| --- | --- |
| [Waves](../../SolitonClassification/HillReturn/Waves.lean) | Existence, comparison and strict positivity |
| [Secants](../../SolitonClassification/HillReturn/Secants.lean) | Two-point linearization with relative error |
| [Return](../../SolitonClassification/HillReturn/Return.lean) | Symmetric square, reciprocity and bounded sequences |
| [Shooting](../../SolitonClassification/HillReturn/Shooting.lean) | Weighted contraction and local inverse |
| [Arclength](../../SolitonClassification/HillReturn/Arclength.lean) | Support equations, pitch and phase |
| [Symmetry](../../SolitonClassification/HillReturn/Symmetry.lean) | Reflection and uniqueness from the turn |
| [Reconstruction](../../SolitonClassification/HillReturn/Reconstruction.lean) | Realization in ordinary arclength |
| [Plane](../../SolitonClassification/HillReturn/Plane.lean) | Plane curves, periods and reduced denominators |
| [Theorem](../../SolitonClassification/HillReturn/Theorem.lean) | Classification and quantitative separation |
| [Audit](../../SolitonClassification/HillReturn/Audit.lean) | Allowed-axiom check |

The supplementary generalization of the comparison argument to other potentials and the analytic dependence remark in the note are outside the Lean claim. Strict differentiability at zero suffices.

## Reproduce

From the SolitonClassification project directory with its pinned Lean and Mathlib, run

```sh
lake exe cache get
lake build SolitonClassification.HillReturn.Audit
python Research/HillReturn/verify_sources.py
lake env python Research/HillReturn/kernel_replay.py
```

The audit checked 1,163 declarations, including 1,161 in the new namespace. Independent kernel replay checked 1,165 safe entries across all ten modules. The only skipped entry is a compiler-generated unsafe recursor for the linear series. No project axioms occur. The only allowed axioms are propositional extensionality, classical choice and quotient soundness. The hash check covers the source files and pinned build configuration. The two TeX documents compile with XeLaTeX.
