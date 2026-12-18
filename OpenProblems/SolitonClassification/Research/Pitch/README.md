# Explicit universal bound on rotation relative to dilation

[中文说明](README.zh.md) · [Six-page proof](Pitch.tex) · [Geometric theorem](../../SolitonClassification/Pitch/Theorem.lean) · [Verification](verification.json)

Part of the [classification problem of Miura and Wheeler, §1.2](https://arxiv.org/html/2404.12619v3#S1.SS2). Every immersed closed similarity profile of the planar free elastic flow has positive dilation coefficient $a$. Either it is a circle up to repetition or its angular coefficient $b$ satisfies

$$
                 |b|\le 10^{128}a .
$$

This deliberately coarse constant is independent of length, number of covers, curvature, winding and crossings. The circle exception is necessary because rotation about its center produces purely tangential velocity. The bound holds also on nonconstant periodic supports without requiring rational planar return.

## Argument

With $P=X\cdot N$, $Q=X\cdot T$, use $F=-aP-bQ$, $G=aQ-bP$, $v=k'$ and $u=k^2/2$. Normalize the peak of $u^2+v^2$ to one. A periodic derivative of the form $(G-kv/2)v^2$ gives a point with $G=kv/2$. Two polynomial primitives bound the dilation current $D=uG-vF-bk$. Its derivative $D'=au-F^2$ keeps the stress high and controls cross terms in the angular current. Excessive rotation would force more angular drift on a subinterval than its two endpoint values allow.

* [Moments](../../SolitonClassification/Pitch/Moments.lean) gives the differential identities and the initial bound.
* [Maximum](../../SolitonClassification/Pitch/Maximum.lean) uses both time directions to control $D$.
* [Angular](../../SolitonClassification/Pitch/Angular.lean) gives the interval contradiction.
* [Theorem](../../SolitonClassification/Pitch/Theorem.lean) undoes the normalization and handles real plane curves with arbitrary translation.
* [Audit](../../SolitonClassification/Pitch/Audit.lean) checks the axioms.

The proof replaces the universal ratio part of the [previous analytical argument](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/research/remaining-open-problems/OpenProblems/SolitonClassification/Research/HighStress/UniversalPitch.md). Further assertions there about high-stress asymptotics are separate. This theorem gives a necessary condition. Enumerating all possible closed profiles at individual ratios remains a separate question.

## Reproduce

From the SolitonClassification project directory run

```sh
lake exe cache get
lake build SolitonClassification.Pitch.Audit
python Research/Pitch/verify_sources.py
lake env python Research/Pitch/kernel_replay.py
```

The Lean 4.33.1 audit covers 742 declarations, including 207 in the new namespace. Independent kernel replay checked 760 safe entries from 32 project modules with zero entries skipped and zero project axioms. A repeated proof generated in two earlier modules was checked under a fresh name. Only propositional extensionality, classical choice and quotient soundness are allowed. The two TeX documents compile with XeLaTeX.
