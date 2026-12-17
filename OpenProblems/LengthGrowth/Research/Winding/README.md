# Where the extra length goes in free elastic flow

[Mathematical proof](Winding.tex) · [中文导读](README.zh.md) · [Lean theorem](../../LengthGrowth/Winding/Theorem.lean) · [Audit](../../LengthGrowth/Winding/AxiomAudit.lean)

This is a geometric analysis of the [logarithmic length example](../Barrier/README.md) for [Miura and Wheeler, §1.2](https://arxiv.org/abs/2404.12619). The theorem `LengthGrowth.Winding.winding_flow` gives all conclusions on one jointly smooth, purely normal, closed free elastic flow of turning number zero.

Write $\rho=(e^2+2+2t)^{1/4}$, $\tau=2\log\rho$, and $4\ell=L(t)/\rho$. Then $\ell=\omega\tau+b_0+o(1)$ with $0.115035<\omega<0.115036$. Normalize positions by dividing by $\rho$. The origin belongs to the curve and is its arclength centroid at every time.

* The normalized diameter tends to a constant strictly greater than $41/20$. The horizontal half-width $H$ has two separated recurrent ranges. There exist $1<b<d$ with $H\le b$ arbitrarily late and $H\ge d$ arbitrarily late.
* Let $\mu_t$ be normalized arclength probability with multiplicities and $\nu$ uniform probability on the unit circle. The dual Lipschitz distance is comparable to $1/\log t$. For $f_0(z)=\big||z|-1\big|$, the limit of $\ell\mu_t f_0$ exists and is at least $1/2$.
* Uniformly over real 1-Lipschitz tests, $\ell(\mu_t f-\nu f)=D_f(-\ell)+o(1)$ with a bounded $2\pi$-periodic coefficient. For $f_b(z)=(|\operatorname{Re}z|-b)_+$ the scaled mean is zero arbitrarily late and at least $(d-b)^2/2$ arbitrarily late. Thus the phase dependence is genuine.

## Argument

[Frame](../../LengthGrowth/Winding/Frame.lean) gives the identity $(X-TP)'=i(K-k)TP$ in arclength, with $P'=1-iKP$. It compares the actual arc $X$ with the model in the frame of the actual unit tangent $T$. [Expansion](../../LengthGrowth/Winding/Expansion.lean) splits the first coefficient into a convergent integral of the profile deviation and the remainder of a turn. [Cone](../../LengthGrowth/Winding/Cone.lean) bounds the squared peak of a nonnegative Lipschitz observation by twice its length integral when it starts at zero. These estimates do not use a flow equation.

For the specific model, [one projected chord](../../LengthGrowth/Winding/Excursion.lean) gives a strict excursion, and [four derivatives](../../LengthGrowth/Winding/OuterLevel.lean) imply that only finitely many parameters realize a given outer radius. A [phase argument](../../LengthGrowth/Winding/Oscillation.lean) gives distinct widths. The proof uses [the actual solution](../../LengthGrowth/Winding/Evolution.lean) and accounts for [its change of labels](../../LengthGrowth/Winding/Physical.lean).

## Verification

Run in the LengthGrowth project folder with its pinned toolchain and Mathlib.

```sh
lake build LengthGrowth.Winding.AxiomAudit
python Research/Winding/verify_sources.py
lake env python Research/Winding/kernel_replay.py
```

The build reaches 754 project modules, including 35 new ones. The geometry adds no numerical certificate. The earlier profile construction uses exact integer tests by kernel reduction. The audit checks 393 declarations under `LengthGrowth.Winding` and 8,321 in total under `LengthGrowth` and `FreeElasticScalar`. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms.

The two auxiliary Python checks compare the sources with the [record](verification.json) and request Lean kernel replay of the compiled objects. The replay checked 9,120 safe entries, skipped six compiler-generated unsafe recursion entries and recognized 31 names already present. It detected zero project axioms. Counts of declarations in selected namespaces and kernel entries use different conventions.
