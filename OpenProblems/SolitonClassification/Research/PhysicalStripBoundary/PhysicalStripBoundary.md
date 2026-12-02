# How far a closed similarity curvature extends in complex arclength

Let $k(s)$ be the signed curvature of a smooth closed planar similarity solution of the free elastic flow, with full arclength period $L>0$. The dilation, rotation, translation and covering multiplicity may be arbitrary. All widths and radii below are measured in the physical arclength coordinate.

## What follows from two periods

If $k$ extends single-valuedly and meromorphically to $|\operatorname{Im}z|<2L$, the curve is a covered circle or a covered Bernoulli lemniscate. Holomorphic extension on that same strip forces a circle. There is a test using derivatives at **just one real point**. If the Taylor series of $k$ at any one real arclength has radius at least $\sqrt{17}\,L/2$, the curve is a covered circle. Thus, for every nonconstant closed similarity curvature and every real $s$,
$$
\limsup_{n\to\infty}
 \left|\frac{k^{(n)}(s)}{n!}\right|^{1/n}>
 \frac{2}{\sqrt{17}\,L}.
$$
The constants are sufficient bounds. Their optimal values remain undetermined. [Two-period classification](../../SolitonClassification/PhysicalTwoPeriodBoundary.lean) · [Single-point Taylor test](../../SolitonClassification/SingleTaylorDiskCircle.lean) · [Real coefficient growth](../../SolitonClassification/PhysicalCurvatureRadius.lean)

## Where a continuation fails

For every closed similarity curve outside the two geometric families above, let $R$ be the supremum of half-widths of strips carrying a single-valued meromorphic representative of its real curvature. Then $0<R<2L$. The curvature extends holomorphically throughout the open strip of half-width $R$. There is some $t\in[0,L]$ such that both $t+iR$ and $t-iR$ admit no meromorphic germ agreeing with that extension from the inside. There is also no compatible physical continuation on a finite cyclic covering of a punctured disk about either point. This includes the ordinary punctured disk. The precise covering condition allows poles on the covering disk away from its center. [Boundary and cover definitions](../../SolitonClassification/BoundaryPowerCover.lean)

At this same $t$, the Taylor series of $k$ has radius exactly $R$, so the limsup in the preceding formula equals $1/R>1/(2L)$. All these assertions hold for the existing primitive rotating solution with exactly two transverse double points. The location result is existential and provides neither numerical coordinates for that solution's singularities nor a geometric enumeration of the remaining similarity profiles. [Physical obstruction and example](../../SolitonClassification/PhysicalCurvatureRadius.lean) · [Cauchy–Hadamard identity](../../SolitonClassification/StripTaylorGrowth.lean)

## Proof

1. Put $M=\max |k|$ on one full real period. A nonconstant closed similarity curvature takes both signs. Its oscillation is at least $M$. The real stress and energy identities imply $LM\ge1$, $0<a\le M^4$, and $|b|\le LM^5$, where $a$ and $b$ are the dilation and rotation coefficients. The scalar differential equation implies that on a holomorphic disk of radius $L$, the center value has modulus at most $16M$. [Scale and disk estimate](../../SolitonClassification/PeriodDiskEstimate.lean)
2. In the strip of half-width $2L$, take $r=19L/20$. Every point on the circle of radius $r$ about a real parameter admits a closed disk of radius $L$ inside that strip. Cauchy's fifth derivative estimate gives $\sup |k^{(5)}|\le16\cdot5!\,M/r^5$. For any two points in a real period, each of the two arcs between them bounds the difference of curvature by the integral of $|k'|$ along that arc. Applying Cauchy–Schwarz and then sharp periodic Wirtinger to the first four derivatives gives
$$
  4\,\operatorname{osc}(k)^2
  \le L^2\left(\frac{L^2}{36}\right)^4
       \left(\frac{16\cdot5!\,M}{r^5}\right)^2 < 4M^2 .
$$
Here $2\pi>6$. The strict inequality contradicts the curvature oscillation of a nonconstant profile. [Periodic estimate](../../SolitonClassification/PeriodicStripOscillation.lean) · [Holomorphic rigidity](../../SolitonClassification/TwoPeriodHolomorphic.lean)
3. At any pole $x$ of a normalized meromorphic representative on a strip of half-width $H$, the scalar equation implies odd reflection through the pole on the common domain. Conjugation gives the reflection at $\bar{x}$. Reflecting the original strip once at each pole and gluing the three representatives increases its half-width to $H+2|\operatorname{Im}x|$. The original pole now lies in the central half. Successive vertical translates by $2(x-\bar{x})$ cover the plane and yield a single-valued meromorphic extension. Global meromorphic rigidity yields the two geometric alternatives. [Reflection and extension](../../SolitonClassification/StripReflectionExtension.lean) · [Interior pole theorem](../../SolitonClassification/AnyStripPole.lean)
4. A single Taylor disk with the stated radius determines the curvature on its entire real diameter by the identity theorem. Period translates agree on overlapping disks, since their real traces coincide on the overlapping real intervals. The translates cover the whole strip of half-width $2L$. Indeed, the nearest translated center differs horizontally by at most $L/2$, and the squared distance is strictly less than $(L/2)^2+(2L)^2=17L^2/4$. [Disk gluing](../../SolitonClassification/PeriodicCurvatureDisk.lean)
5. The analytic stress equation and compactness of a real period first give a positive extension width. Normalized representatives agree on nested strips and glue up to the supremal width. A pole inside would give global meromorphic curvature. If each upper boundary point in one period admitted a compatible meromorphic germ, compactness would give a uniform band of continuation. The overlaps agree by the identity theorem and the lower boundary follows by conjugation. This contradicts maximality. Local finite-cover descent rules out compatible finite cyclic coverings at the resulting two points. Finally the disk about $t$ of radius $R$ lies inside the holomorphic strip. Any larger Taylor radius would extend the physical germ across $t+iR$, giving the claimed exact radius and coefficient growth. [Positive width](../../SolitonClassification/StripPositiveWidth.lean) · [Maximal strip](../../SolitonClassification/MaximalStripBoundary.lean) · [Taylor radius](../../SolitonClassification/StripTaylorRadius.lean)
