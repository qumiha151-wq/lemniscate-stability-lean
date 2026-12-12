# The first physical interval for the stored initial curve

[**first_physical_interval**](../../Migration/QuarterFirstPhysical.lean)
starts from the [closed 500-mode reference](../../Migration/ReferenceImmersion.lean)
in its original labels. It has no input hypotheses. It constructs a periodic
immersion $X(t,s)$ with $X(0,s)=\mathrm{curve}(s)$ and a tangential speed
$A(t,s)$. The spatial slices are $C^5$ on the closed time interval. In its
interior the equation is
$$
 \partial_t X=A T-(\partial_\ell^2 k+k^3/2)N,
$$
where $\ell$ denotes arclength. The theorem gives physical final time $H$ and
native final time $w$ satisfying
$$
 4.5\cdot10^{-10}\le H\le 6\cdot10^{-10},\qquad w=2^{-43}.
$$

## Construction

[QuarterReferenceData](../../Migration/QuarterReferenceData.lean)
uses a constant family solely to evaluate the launch coordinates at time zero.
It verifies the smooth phase and the derivative of the reference in the
fixed increasing labels $s=\lambda(x)$. The [three verified energy
comparisons](ThirdVerified.md) then give a unique solution of the spectral
Picard equation over the four windows and a bound on every trace.
The uniqueness statement concerns the Picard equation.

[QuarterFixedReality](../../Migration/QuarterFixedReality.lean) and
[QuarterNativeFixed](../../Migration/QuarterNativeFixed.lean) recover
the real phase $\theta$ and the positive scale $\rho$ from this same solution
over its entire interval. [QuarterPhysicalClock](../../Migration/QuarterPhysicalClock.lean)
and [QuarterOriginalLabels](../../Migration/QuarterOriginalLabels.lean)
invert the clock and return to the initial labels. The resulting
[PhysicalRun](../../Migration/QuarterReferenceOrbit.lean) satisfies
$$
  t=\int_0^{u(t)}\rho(v)^4\,dv,\qquad
  \partial_x X(t,\lambda(x))=\rho(u(t))e^{i\theta(u(t),x)},\qquad u(H)=w.
$$

## What is controlled

[QuarterTraceJets](../../Migration/QuarterTraceJets.lean) compares the
spectral traces of two paths even when their time intervals differ.
At the last endpoint the encoded norm of the difference from archive
window number 3 is strictly below $6\cdot10^{-9}$. The four windows are
numbered from zero. For the entire closed interval, write $a(u,x)$ for
the real archive angle. The [angle estimates](../../Migration/QuarterReferenceJets.lean) are
$$
 |\theta-a|<6\cdot10^{-9},\qquad
 |\theta_x-a_x|<0.0000123,\qquad |\theta_{xx}-a_{xx}|<0.0252.
$$
The caps $|\theta_x|\le966$ and $|\theta_{xx}|\le185001$ bound the
mean stress. [QuarterReferenceTime](../../Migration/QuarterReferenceTime.lean)
integrates the resulting bounds on the logarithmic scale to obtain
$7.95\le\rho\le8.45$ and the stated time interval.

For $u=u(t)$ and $r=\rho(u)$, the [physical estimates](../../Migration/QuarterReferenceGeometry.lean)
at the point $X(t,\lambda(x))$ are
$$
 |T-e^{ia}|<6\cdot10^{-9},\qquad
 |r k-a_x|<0.0000123,\qquad
 |r^2\partial_\ell k-a_{xx}|<0.0252.
$$
Integrating the tangent gives the [relative position estimate](../../Migration/QuarterReferencePosition.lean)
for every $0\le x\le 2\pi$,
$$
 \left|X(t,\lambda(x))-X(t,\lambda(0))-
 r\int_0^x e^{ia(u,y)}\,dy\right|<3.2\cdot10^{-7}.
$$
It uses the actual scale and the actual base point of the evolving curve.

## Scope

The same solution remains above height $1/2000$ on some positive initial
subinterval. The theorem leaves the length of that subinterval unspecified.
A proof of migration still requires control beyond the first archive,
including the absolute displacement and a final separation estimate.
