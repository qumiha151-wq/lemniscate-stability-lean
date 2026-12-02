# Two criteria for a covered circle

Let $k(s)$ be signed arclength curvature of a smooth closed self-similar free elastic flow. Assume a single-valued meromorphic continuation outside a closed countable set of nonreal arclengths. Each of the following conditions forces the actual curve to be a covered circle. It suffices for the asserted relation to hold on any sequence of distinct real arclengths with a finite accumulation point.

* There are a nonzero real frequency $w$ and a nonzero complex polynomial $P$ in two variables such that $P(\exp(iws),k(s))=0$. The closing period and the wave frequency may be incommensurate. [Geometric theorem](../../SolitonClassification/AlgebraicWaveRigidity.lean)
* The curvature satisfies a monic polynomial equation whose coefficients are entire functions of complex arclength. There is no growth bound on these coefficients. [Geometric theorem](../../SolitonClassification/IntegralCurvatureCircle.lean)

For the first assertion, the previous classification leaves constant curvature or a nonconstant elliptic curvature. Suppose the latter has a period $v$ with nonzero imaginary part. The identity theorem propagates the polynomial relation. At $s+nv$ the curvature remains $k(s)$ while the magnitudes of the exponential coordinates form a nonconstant geometric progression. The polynomial in the exponential variable therefore vanishes identically at every fixed value $k(s)$. A nonzero coefficient polynomial would then vanish on the entire range of the continuous nonconstant curvature, an infinite set. [Period and polynomial proof](../../SolitonClassification/EllipticWavePolynomial.lean)

For the second assertion, the continuation fills the countable exceptional set. At any putative pole divide the equation by the highest curvature power. The leading term becomes one and every lower term tends to zero, a contradiction. The curvature is entire, so the earlier rigidity theorem gives the circle parametrization. [Pole removal](../../SolitonClassification/IntegralCurvatureRegularity.lean) · [Countable-set continuation](../CountableExceptionalSet/CountableExceptionalSet.md)

Both results include the continuation hypothesis. They allow arbitrary geometric rotation and translation parameters and identify the real positions on the curve. The complete classification of arbitrary smooth closed self-similar profiles remains open.
