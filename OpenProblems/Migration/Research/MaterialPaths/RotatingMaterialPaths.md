# Material paths on a rotating free elastic expander

The primitive rotating closed solution with turning number \(-1\) has the following behavior in its physical normal parametrization. Each material point eventually lies arbitrarily far on either side of **every fixed straight line**, at arbitrarily late times. In similarity coordinates each such point approaches one stationary label. Within each open interval between successive stationary labels, the same conclusion about the signed distances holds *simultaneously* for all points of any compact material subarc. The convex hulls of the entire curve at all times share the similarity centre and a fixed disk. [Certified orbit and common disk](../ForceLobes/ForceLobesAndMigration.md)

## The normal parametrization

Write the initial unit-speed profile as \(X(s)\), the unit tangent as \(T\), and \(N=iT\). Take the similarity centre as origin. Set \(q=X\cdot T,\ p=X\cdot N\). If the outward scale is \(e^{a\tau}\) and the rotation angle is \(\omega\tau\), the physical elastic time is \(t=(e^{4a\tau}-1)/(4a)\) at initial scale one. Here \(a>0\). The quantity \(h=aq-\omega p\) is the tangential component of \(aX+\omega iX\). A material point in the normal gauge therefore follows
\[
 \xi'(\tau)=-h(\xi(\tau)),\qquad
 Y(\tau)=e^{a\tau}e^{i\omega\tau}X(\xi(\tau)).
\]
Its normal velocity in similarity time is the rotated and scaled normal component of \(aX+\omega iX\), namely \(ap+\omega q=-F\) with \(F=k''+k^3/2\). Since \(d\tau/dt=e^{-4a\tau}\) and force scales as \(e^{-3a\tau}\), this gives exactly the physical elastic normal velocity. The periodic smooth field \(-h\) has a bounded derivative, so every initial label determines a unique global solution. The Lean convention uses \(b=\omega/a\). [Tangential speed and normal labels](../../Migration/PhysicalMaterialSpiral.lean)

## A stationary label traps each neighboring trajectory

Whenever \(h\) has a zero, its period translates provide two stationary barriers around every initial parameter. ODE uniqueness prevents crossing a stationary label. Every other label stays in one component of the complement of the zero set. Its parameter is monotone and bounded, hence converges to an endpoint \(s_*\). At a limit with \(h(s_*)\ne0\), the derivative would eventually have constant sign and absolute value bounded below, contradicting convergence. A stationary initial label remains fixed. [Checked scalar ODE convergence](../../Migration/MaterialLabelLimit.lean)

Suppose also that the curve avoids its similarity centre. In the rotating frame
\[
 e^{-a\tau}e^{-i\omega\tau}Y(\tau)\longrightarrow X(s_*)\ne0 .
\]
For any unit direction \(e\), choose the phase that aligns \(X(s_*)\) with \(e\), and the phase a half-turn later. At successive repetitions of either phase the normalized projections tend respectively to \(|X(s_*)|\) and \(-|X(s_*)|\). The factor \(e^{a\tau}\) diverges. This proves the two unbounded signed excursions and, by continuity, repeated crossings of every line perpendicular to \(e\). An arbitrary fixed similarity centre adds a constant to each projected height. [Checked late excursions](../../Migration/SpiralMaterialProjection.lean)

For a compact subarc of a single open interval between stationary labels, its endpoint trajectories tend to the same limiting endpoint of that interval. All the intermediate labels remain between them by uniqueness. Continuity of \(X\) then gives uniform convergence in the rotating frame. The same two sequences of phases work for the entire subarc. The convergence and excursion statements concern the profile-relative position; no assertion about the absolute error after multiplication by the growing scale is needed.

For the named primitive orbit, \(a=1\) and \(0.10<\omega<0.11\). Its validated interval replay finds all 74 force zeros, all simple. At every zero \(h\ne0\), and \(h\) takes both signs among these zeros. Thus \(h\) has a stationary zero somewhere, while \(h=F=0\) occurs nowhere. Since \((h,F)\) is an invertible linear transformation of the tangent and normal coordinates of the position, the profile avoids its centre. These are the hypotheses used above. [Orbit replay and its input](../ForceLobes/force_indices.py) · [Signed counts](../ForceLobes/force_indices.json) · [Lean equivalence for a centre passage](../../Migration/ForceLobeJet.lean)

## If the tangential speed never vanishes

There is a second proof of repeated crossings for every noncircular, centre-avoiding rotating similarity profile with \(h\) everywhere nonzero and \(\omega\ne0\). Write \(X=r e^{i\phi}\) along a lifted period of length \(L\), and write \(w\) for the winding about the centre. Unit speed and the definition of \(h\) give
\[
 1/r^2=(r'/r)^2+\phi'^2,\qquad h/r^2=a r'/r+\omega\phi'.
\]
Put \(\sigma=\operatorname{sign} h,\ P=\int_0^L ds/|h|\). Then \(\int|h|/r^2=\sigma\omega\,2\pi w>0\). Since \(r\) is nonconstant for a noncircular regular image, the first identity gives \(\int ds/r>\int|\phi'|ds\ge2\pi|w|\). Cauchy–Schwarz now yields
\[
 P\,|\omega|\,2\pi|w|
  = \left(\int {ds\over|h|}\right)\left(\int {|h|\over r^2}ds\right)
 \ge \left(\int ds/r\right)^2 > (2\pi|w|)^2 .
\]
A normal material label goes through \(-\sigma\) periods in time \(P\), so its actual polar angle changes by \(\omega P-\sigma 2\pi w\), strictly of the same sign as \(\omega\). In successive equal clock periods these increments accumulate without bound. Continuity gives arbitrarily late exact phases pointing in either prescribed direction. Meanwhile \(e^{a\tau}\min r\to\infty\), proving the excursions.

## Verification scope

Lean verifies the normal tangential-speed identity, convergence of every solution of the label ODE when there is a stationary label, and both late signed height bounds from the actual coordinate profile and the force hypotheses of the named example. The ODE existence, uniform subarc assertion, the everywhere-nonzero-speed argument and the application of the independent interval certificate are written proofs. A single compact arc can omit the portions of the curve responsible for its global convex hull. Existence of strict separation of two entire closed time slices remains open.

