# The dissipation cost of local tangent turns

Let a material arc of a smooth closed immersed curve lie in a strip of half-width \(r>0\). Write \(F=\kappa_{ss}+\kappa^3/2\) and let \(ds\) denote physical arclength. If the arc has at least \(n\) full turns of net signed curvature, then

\[
  2^{-160} n\ \leq\ r^5\int_{\mathrm{arc}} F^2\,ds,
  \qquad 2\pi n\leq\left|\int_{\mathrm{arc}}\kappa\,ds\right|.
\]

The endpoints are free. The ambient curve may cross itself and may extend far outside the strip. The theorem also applies once to any arc whose tangent image covers the unit circle, including arcs whose signed curvature integral vanishes. The linear dependence on the number of turns has optimal order. A circle of radius \(r\) traversed \(n\) times has \(r^5\int F^2ds=\pi n/2\).

## A long hairpin can have zero net turn

Suppose a confined arc has length at least \(65536r\). Project its unit tangents onto the strip axis. If one projection is at least \(1/2\) and another is at most \(-1/2\), the same cost holds,

\[
 r^5\int_{\mathrm{arc}} F^2ds\geq 2^{-160}.
\]

The tangents may reverse direction and return to the initial angle. The signed curvature integral can therefore vanish, and the tangent need only visit part of the unit circle. Each disjoint arc meeting these hypotheses contributes its own cost. The length condition is part of this result.

## Local strips at an energy–length record

At a fixed time take disjoint material arcs with independent strip half-widths \(r_i\), axes, and centers. Let \(n_i\) count the full net turns on each arc. Opposite orientations contribute with the same sign. Summing the local estimates yields

\[
 Q=\sum_i\frac{n_i}{r_i^5}\leq 2^{160}D(t).
\]

For a normal free elastic flow, set \(P(t)=E(t)L(t)\). At every positive time when \(P(t)\) equals its running maximum, \(D(t)L(t)^2\leq 2E(t)^3\). Consequently

\[
 QP(t)^2\leq 2^{161}E(t)^5.
\]

Even a single full turn at a record needs an energy-normalized local half-width \(E(t)r\geq 2^{-161/5}P(t)^{2/5}\). If every sufficiently high positive record admits disjoint arcs with \(QP^2>2^{161}E^5\), the running maxima are bounded and \(L(t)\leq C(1+t)^{1/4}\). This criterion uses only the arcs supplying the turns. The existence of such arcs at every high record is open.

## Proof of the local estimate

Rescale to unit half-width. The Frenet stress \(S=\kappa^2T/2+\kappa_sN\) obeys \(S_s=FN\) and \(S\cdot T=\kappa^2/2\). Suppose the squared force integral on the arc is below \(2^{-160}\). Cauchy–Schwarz bounds the oscillation of \(S\) by \(2^{-30}\) on every subinterval of length at most 131072.

Use strip coordinates with horizontal real axis. At a point of an arc of length at least 65536, one can choose a length-65536 window through that point. If \(\lVert S\rVert\geq 1/400\) there, the frozen-stress chord estimate gives a chord within 256 of a displacement of at least 2048 in the direction of \(S\). The strip bounds the vertical component of the chord by 2, giving \(|S_y|\leq\lVert S\rVert/7\). At a point with \(\lVert S\rVert\leq 1/400\), use a window of length 4 instead. Small stress variation bounds \(|\kappa|\) by \(1/12\). The mean-value theorem supplies a tangent with \(|T_y|\leq 1/2\) in that window, hence \(|T_y|\leq5/6\) at the original point.

The continuous scalar \(S_x+T_x/200\) never vanishes. Indeed, at low stress a zero would imply both \(|T_x|\leq 1/2\) and \(|T_y|\leq 5/6\), contradicting unit speed. At high stress, \(|S_y|\leq |S_x|/6\). A zero and \(S\cdot T\geq0\) would imply \(|T_x|\leq1/6\), incompatible with \(\lVert S\rVert\geq 1/400\) and \(|S_x|=|T_x|/200\). The scalar has opposite signs at the two horizontal unit tangents. A long arc that covers the tangent circle therefore exceeds the assumed cost.

The same scalar detects a substantial reversal on a long arc. Where \(T_x\geq1/2\), low stress gives \(S_x+T_x/200\geq0\), and the nonvanishing result makes this strict. At high stress a negative value would require \(S_x<0\). Then \(S\cdot T\geq0\) and \(|S_y|\leq|S_x|/6\) would force \(T_x\leq1/6\). Reversing the strip axis gives a negative scalar wherever \(T_x\leq-1/2\). Continuity excludes both projections on the same cheap arc.

On a shorter cheap arc, a high-stress point would rule out the tangent opposite its frozen stress direction throughout the arc. If stress is low everywhere, the length-4 estimate excludes vertical tangents whenever the arc has length at least 4. On a shorter arc the curvature bound directly excludes an antipodal tangent pair. This proves the one-turn estimate for every arc length.

The primitive of the actual curvature provides a continuous tangent angle. The intermediate value theorem finds a full traversal for each successive net increment of magnitude \(2\pi\). Additivity of the integral gives the factor \(n\). Positive spatial dilation preserves the integrated curvature and multiplies the squared-force integral by the inverse fifth power of the dilation. Change of variables then gives the material-arc statement with the original parametrization.

## Lean entry points

- [Local stress and tangent windows](../../LengthGrowth/ActualFlow/StripTurnWindows.lean)
- [The continuous direction scalar](../../LengthGrowth/ActualFlow/StripTurnDirection.lean)
- [Opposed tangents on a long confined arc](../../LengthGrowth/ActualFlow/StripHairpinDirection.lean)
- [The free-end arc estimate and partition sum](../../LengthGrowth/ActualFlow/StripTurnCounting.lean)
- [Turning count from the signed curvature and the integer rotation index](../../LengthGrowth/ActualFlow/StripTurningNumber.lean)
- [Physical material arcs at arbitrary strip width](../../LengthGrowth/ActualFlow/StripMaterialTurns.lean)
- [Independent local strips and the fourth-root record criterion](../../LengthGrowth/ActualFlow/StripLocalTurnRecords.lean)
