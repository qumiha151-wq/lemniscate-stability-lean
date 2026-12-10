# The Fourier equation for an actual elastic immersion

Let a smooth periodic immersion move by free elastic normal velocity. Its material labels may have nonuniform speed, and its tangential motion is arbitrary. Fix two times $a<b$ inside the smooth time interval. If the initial tangent has zero signed total turning, the motion determines a solution of the exact Fourier integral equation on the entire corresponding compact time slab. The curve represented by this solution has exactly the original image at every physical time.

The zero-turning theorem uses the integral of curvature against arclength on the single initial slice. If a differentiable periodic initial tangent angle $\phi$ is known, the launch value equals this angle pointwise after the canonical arclength change. The conclusions include both endpoints. [Geometric realization](../../Migration/MaterialImmersionOrbit.lean)

## Constructing the angle and time variable

Write $g=|D_x|$, $k$ for signed curvature and $\omega$ for the normal component of the arclength derivative of velocity. Fix a real tangent angle $q$ at the launch basepoint. Its continuation at $(t,x)$ is

$$
q+\int_a^t\omega(r,0)\,dr+\int_0^x k(t,s)g(t,s)\,ds .
$$

The Frenet equations give its spatial derivative $kg$, and the time derivative of $kg$ is the spatial derivative of $\omega$. Consequently the angle has time derivative $\omega$, and its complex phase represents the actual tangent. Its jump over one period is constant in time and equals the initial signed total curvature. [Angle construction](../../Migration/MaterialAngleLift.lean) · [Period jump](../../Migration/MaterialAnglePeriod.lean) · [Identification at launch](../../Migration/MaterialInitialAngle.lean)

After switching to uniform arclength labels and removing the average tangential velocity, let $\rho=L/(2\pi)$. The native time at physical time $t$ is $\int_a^t \rho(r)^{-4}\,dr$. Its inverse exists on the closed slab and has derivative $\rho^4$ in the interior. Sampling the angle at this inverse clock gives the Fourier solution. [Time change](../../Migration/MaterialNativeClock.lean) · [Sampling](../../Migration/MaterialAngleSampling.lean) · [Fourier equation](../../Migration/MaterialFixedFromClock.lean) · [Geometric coordinates](MaterialSpacetimeInverse.md)

## Scope for the migration example

The forward version assumes that the periodic immersion has a smooth extension across the endpoints. The normal velocity law is needed only for $a<t<b$. Both endpoint angles and the images of the curves are retained. Thus the initial slice may be the starting boundary of the physical equation. Constructing a smooth extension from purely one-sided regularity is a separate step. The specific half-plane claim further depends on comparison with the reference data across all 454 physical half-slabs and reconstruction of the curve's position. [Forward-time theorem](../../Migration/MaterialInteriorOrbit.lean) · [Change of labels on the physical interval](../../Migration/MaterialInteriorGauge.lean)
