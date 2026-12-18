# High stress forces small relative rotation

[中文](README.zh.md) · [Eight-page proof](Decay.tex) · [Main Lean result](../../SolitonClassification/Decay/Theorem.lean) · [Verification](verification.json)

On a noncircular free-elastic similarity profile let $a$ be dilation, $b$ rotation, $\beta=|b|/a$, $\sigma=\sqrt{k^4/4+(k')^2}$ and $H=\max\sigma$. Write $\rho$ for the maximum distance to the similarity center. Absolute constants satisfy

$$\beta^6 H^2\le K a,\qquad\beta^6a\rho^4\le C.$$

If $\min\sigma\ge\delta^2 H$ for $\delta>0$, then $\beta^2\delta^6 H^2\le J a$. The constants are explicit and very coarse. The formal theorem permits translations and multiple covers.

At unit dilation the pitch bound decays like $H^{-1/3}$ in general, and like $H^{-1}$ with a fixed positive relative lower stress. For a family with varying dilation, divergence of $H^2/a+a\rho^4$ forces $\beta$ to tend to zero. No conclusion about the number of primitive periodic orbits in a bounded set is included.

## Proof map

- [Track](../../SolitonClassification/Decay/Track.lean) uses unit stress and the slow projections. [Primitives](../../SolitonClassification/Decay/Primitives.lean) cancels the two oscillating terms by exact identities.
- [Angular](../../SolitonClassification/Decay/Angular.lean) adds a radial current to keep strict dissipation near the center. [Radial](../../SolitonClassification/Decay/Radial.lean) differentiates a bounded angle.
- [Weight](../../SolitonClassification/Decay/Weight.lean) absorbs the error near small stress pointwise. [Period](../../SolitonClassification/Decay/Period.lean) uses periodic extrema and one interval at maximal stress.
- [Gap](../../SolitonClassification/Decay/Gap.lean) rescales to arbitrary periodic supports, including both signs of rotation. [Theorem](../../SolitonClassification/Decay/Theorem.lean) gives the comparison on actual curves and the limit along escaping families.

## Verification

From the SolitonClassification project with its pinned Lean 4.33.1 and Mathlib dependencies, run

```sh
python Research/Decay/verify_sources.py
lake build SolitonClassification.Decay.Audit
lake env python Research/Decay/kernel_replay.py
```

The independent replay checked 1,452 safe entries from 46 project modules without skips, including a duplicate proof rechecked under a fresh name. The axiom audit covered 1,434 declarations, 450 in this namespace, allowing only propext, Classical.choice and Quot.sound. No numerical approximation was used.
