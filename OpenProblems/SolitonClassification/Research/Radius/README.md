# Three maxima on a closed elastic similarity profile

[中文](README.zh.md) · [Seven-page proof](Radius.tex) · [Main Lean theorem](../../SolitonClassification/Radius/Theorem.lean) · [Verification](verification.json)

Let $a$ be dilation, $b$ rotation, $k$ signed curvature and $X$ position relative to the similarity center. The normal velocity law permits a constant translation. Write

$$H=\max\sqrt{k^4/4+(k')^2},\qquad M=\max |k|,\qquad \rho=\max |X|.$$

`ClosedSimilarity.Radius.three_maxima` gives $a>0$ and simultaneous estimates with explicit positive absolute constants.

$$c a\rho^2\le H\le C a\rho^2,\qquad fH\le M^2\le 2H.$$

The three maximizers may differ. There is no smallness, turning, embedding or period hypothesis. In particular no bound on the covering multiplicity is required. With $H=1$, `normalized_dilation` also gives $a\le2$. The constants in the two-sided comparison are large. The orbit classification problem still includes determining the full set of primitive returns.

## Proof map

1. [Selection](../../SolitonClassification/Radius/Selection.lean) picks a point by maximizing stress minus a distance penalty. The same local scale works there and at a farthest point.
2. [Current](../../SolitonClassification/Radius/Current.lean) controls a signed current in both time directions. [Contact](../../SolitonClassification/Radius/Contact.lean) excludes arbitrarily small stress compared to the radius through two short intervals.
3. [Reverse](../../SolitonClassification/Radius/Reverse.lean) uses one interval at maximal stress. [Geometry](../../SolitonClassification/Radius/Geometry.lean) treats circles separately and locates the center of an arbitrary generator.
4. [Theorem](../../SolitonClassification/Radius/Theorem.lean) bounds the acceleration and turns a stress maximum into a curvature excursion.

## Reproduction

From the SolitonClassification project directory, use its pinned Lean 4.33.1 and Mathlib. With dependencies available, run

```sh
python Research/Radius/verify_sources.py
lake build SolitonClassification.Radius.Audit
lake env python Research/Radius/kernel_replay.py
```

The independent replay checked 1,001 safe entries from 38 project modules. It skipped no entries and rechecked one duplicate proof under a fresh name. The axiom audit covered 983 declarations, including 234 in this namespace. Only propext, Classical.choice and Quot.sound are allowed. No numerical integrations or native evaluation certificates enter this result.
