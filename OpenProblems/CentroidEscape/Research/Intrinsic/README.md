# An escaping centroid from two observations

[中文导读](README.zh.md) · [Proof in ten pages](Intrinsic.tex) · [Statement](../../CentroidEscape/Intrinsic/Solution.lean) · [Verification](verification.json)

For the free elastic flow of a smooth immersed closed plane curve there is a solution whose arclength centroid has first coordinate $c(1+4t)^{1/4}$ for every $t\ge0$, with $c>1/60$. The parametrization is jointly smooth for $t>-1/4$, the initial length is at most $15$, and the velocity for $t\ge0$ is purely normal. This answers the centroid question of [Miura and Wheeler, Section 1.2](https://arxiv.org/abs/2404.12619v3). The question of half-plane migration has a separate project.

## The geometric argument

For the horizontal projection $x$ of a unit-speed curve, $x(0),x(h)\ge m$ imply

$$
\frac1L\int_0^L x\,ds\ \ge\ m-\frac{h^2}{4L}-\frac{(L-h)^2}{2L}.
$$

Taking $h=35L/64$, $L\le 7.5$ and $m=1.35$ already gives a strictly positive lower bound. The proof uses the maximum of two straight lines with slopes $\pm 1$. Reflection doubles the integral and the length. This removes the moment equation entirely. The [general two-point bound](../../CentroidEscape/Intrinsic/TwoPoints.lean) works for every real 1-Lipschitz function.

In the moving frame, $Z=e^{i\theta}(F+iG)$ has derivative $i\beta e^{i\theta}$. Taking the dilation coefficient $\beta$ as a parameter fixes the shooting interval. A single cosine polynomial for each component of one prediction and three responses suffices on this interval. A weighted quadratic form cancels the frame rotation. One exact integral bounds its growth rate. The same comparison controls a solution and the difference of two errors. A contraction enforces three endpoint conditions.

## Reproduction

Work in the project directory containing `lakefile.lean`. Keep the checked-in manifest. Lean 4.33.1 and the pinned Mathlib are required. Run the named target to check exactly this proof and its project dependencies.

```sh
lake exe cache get
lake build CentroidEscape.Intrinsic.AxiomAudit
```

The terminal statement is `CentroidEscape.Intrinsic.centroid_escape`. Two local compilations used separate project object directories, a shared external dependency cache and the pinned compiler. The 40 modules include 11 older geometry and regularity sources. The audit found 1,097 declarations in the imported CentroidEscape namespace. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The new files use `decide +kernel` for the finite checks. The included [source verifier](verify_sources.py) checks normalized hashes and imports separately.

```sh
python Research/Intrinsic/verify_sources.py
python Research/Intrinsic/check_integers.py
```

The second command independently checks the integers by direct Laurent polynomial convolution with Python 3.10 or newer. It reads the actual coefficient lists. It is optional. A separate [proposal generator](regenerate.py) uses python-flint to reproduce all 4,340 coefficients and four constants from the specified initial guesses. Neither Python program enters the Lean proof.

## Scope

This proof establishes divergence. An earlier, separate argument uses three chains of 24 polynomial pieces to give a narrower enclosure for its escape coefficient. No equality of the two witnesses is assumed. The theorem does not assert embeddedness or migration.
