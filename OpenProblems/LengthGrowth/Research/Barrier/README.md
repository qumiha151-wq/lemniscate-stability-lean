# A rotating profile for logarithmic length growth

[中文导读](README.zh.md) · [Proof in thirteen pages](Barrier.tex) · [Closed flow](../../LengthGrowth/ActualFlow/SmoothOutcome.lean) · [Verification](verification.json)

[Miura and Wheeler, Section 1.2](https://arxiv.org/abs/2404.12619) ask whether a free elastic flow can grow faster than the fourth root of time. There is a smooth, immersed, closed, zero-turning solution in the plane with purely normal velocity and

$$
 L(t)/(t^{1/4}\log t)\longrightarrow 2\cdot2^{1/4}\omega>0.
$$

This is an existence result. The curve may cross itself. The precise fastest growth among all initial data remains outside this theorem.

## A single interval

The four equations for a rotating profile have a cancellation. Write $T$ for the complex unit tangent. When $F'=kG+\alpha$ and $G'=\beta-kF$ we have $(T(F+iG))'=(\alpha+i\beta)T$. The same skew terms cancel in the first variation of a weighted quadratic form. Its remaining four cross terms satisfy a sharp sum of squares inequality. A single scalar comparison now controls both individual errors and divided differences of the error for the entire shooting square.

The [existence theorem](../../LengthGrowth/Barrier/Theorem.lean) uses thirteen polynomials in one variable on $0\le s\le48$. They encode the four active fields, two columns of variations and the comparison radius. There is no subdivision in the proof. The check uses 6,381 integer coefficients and three frequency constants. The two decaying directions at infinity give a contraction argument on the half-line.

[ShortLocalization](../../LengthGrowth/ActualFlow/ShortLocalization.lean) now calls this theorem. The later PDE and reparametrization proofs are unchanged. The older segmented proof remains separately accessible in the full repository. Its extra sign tests are unnecessary for this question.

## Checking the result

In the length project, use the pinned Lean 4.33.1 and Mathlib manifest. The first build checks the entire profile proof including dependencies. The second target also checks the flow construction and the final theorem.

```sh
lake exe cache get
lake build LengthGrowth.Barrier.AxiomAudit
lake build LengthGrowth.Barrier.FlowAudit
```

The targets have 235 and 719 reachable project modules, respectively. The first audit checks 568 declarations under `LengthGrowth.Barrier`. The second covers 7,928 declarations in `LengthGrowth` and `FreeElasticScalar`. Both restrict dependencies to `propext`, `Classical.choice` and `Quot.sound`. The integer tests use `decide +kernel`. There is no project axiom trusting a numerical computation.

After building, the following supplementary checks are available with Python 3.10 or later.

```sh
python Research/Barrier/verify_sources.py
python Research/Barrier/check_integers.py
lake env python Research/Barrier/kernel_replay.py
```

The first checks normalized source hashes, project imports and build settings. The second independently checks the rows in the Lean input by integer convolution. The last starts a Lean process importing only external dependencies and replays the project objects in dependency order. Its [report](verification.json) records the safe entries, compiler-side entries and previously known names separately. It uses the same Lean kernel as the build.

[regenerate.py](regenerate.py) uses python-flint to propose and reproduce every coefficient from initial guesses. Its internal mesh is only used in the search. Neither the generator nor the independent checks are imported into the proof.
