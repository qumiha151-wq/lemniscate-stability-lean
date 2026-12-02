# Squared curvature of a rotating closed similarity solution

Let a smooth closed immersed plane curve satisfy the free-elastic similarity law with dilation parameter $a$, rotation parameter $b\ne 0$, and an arbitrary constant translation term. Write $k$ for its signed curvature in real arclength. Suppose there is a closed countable set $S\subset\mathbb C$ disjoint from the real axis and a single-valued function $g$ meromorphic on $\mathbb C\setminus S$, holomorphic at each real point, whose real trace equals $k^2$. The curve is a covered circle. More precisely, for some real $K\ne0$ and complex $O,Z$ with $Z\ne0$, its complex position is $O+Z e^{iKs}$ for every real arclength $s$. The case $S=\varnothing$ includes a function meromorphic on the whole plane.

## Recovering the sign

In centered stress coordinates the equations are

$$
k'=v,\qquad v'=F-\tfrac12 k^3,\qquad F'=kh-b,\qquad h'=a-kF.
$$

Every nonconstant solution admits a real point with $kv\ne0$. Indeed, if $kv=0$ everywhere and $v$ were nonzero at some point, it would be nonzero on an interval there. On that interval $k=0$, contradicting $k'=v$. Thus $v\equiv0$ and $k$ is constant.

For a nonconstant solution take the local holomorphic stress solution through such a point. Its real germ is the physical stress trajectory. The complex identity theorem identifies $g$ with the square of its curvature germ. On a sufficiently small chart define

$$
U=\frac{g'}{2g},\qquad B=U'+U^2+\tfrac12g,\qquad C=B'+UB.
$$

The stress equations give $U=v/k$, $B=F/k$, and $C=h-b/k$. Differentiating the last equality gives $C'-a+gB=bv/k^2$. Hence the differential expression

$$
\frac{g(C'-a+gB)}{bU}
$$

is equal to $k$ on this chart. It is single-valued and meromorphic wherever $g$ is meromorphic. Take its meromorphic normal form on $\mathbb C\setminus S$. Local agreement propagates along the real axis by uniqueness for real-analytic functions and the removability of any apparent real pole in a germ agreeing with the physical solution. This gives the required meromorphic continuation of the signed curvature with the same exceptional set.

The classification for signed curvature with countably many possible exceptional points now applies. Its Bernoulli conclusion requires $b=0$, leaving precisely the circle conclusion. A constant curvature already has an entire continuation and is covered by the same classification.

## Lean declarations

The local calculation is implemented in [SquareStressReconstruction.lean](../../SolitonClassification/SquareStressReconstruction.lean). The geometric conclusions are `ClosedSimilarity.ClosedUnitFrenetCurve.rotating_square_countable_circle` and `ClosedSimilarity.ClosedUnitFrenetCurve.rotating_square_curvature_circle` in [RotatingSquareCurvature.lean](../../SolitonClassification/RotatingSquareCurvature.lean). The assumptions still allow arbitrary singular behavior at the excluded complex points. The existence of such a continuation for a general rotating profile is a separate question.

