# Recovering the physical curve from the Fourier angle

For a smooth closed free elastic flow with zero initial turning, two material parametrizations that start at the same parametrized immersion have the same image at every physical time on their common closed interval. The material periods agree. The normal elastic equation is used only in the interior. Both endpoint images are included.

[General image uniqueness and the theorem for the 500-mode reference](../../Migration/GeometricFullComparison.lean)

## The physical scale and the position

Write $x$ for the uniform spatial label of period $2\pi$, $\rho=L/(2\pi)$, $t$ for physical time, and $d\tau=\rho^{-4}dt$. Let $\theta$ be the real angular lift. Brackets denote the average in $x$. Set

$$
H=\theta_{xx}^2-\tfrac12\theta_x^4,\qquad
J(x)=\int_0^x(H-\langle H\rangle)\,dy.
$$

The tangential and normal components of $\rho^3 X_t$ in the canonical uniform parametrization are

$$
A=J-\langle J\rangle-\theta_x\theta_{xx},\qquad
B=-\theta_{xxx}-\tfrac12\theta_x^3.
$$

The zero tangential mean fixes the constant in the primitive. With $T=e^{i\theta}$, the three recovery equations are

$$
(\log\rho)_\tau=-\langle H\rangle,\qquad
t_\tau=\rho^4,\qquad
X_\tau=\rho(AT+BiT).
$$

Equal angular fields and equal initial scale and position therefore give equal scales, clocks and positions. In particular, the recovery controls absolute translation. This matters for the question of whether a curve crosses a fixed line. [Velocity components](../../Migration/AngleVelocityRecovery.lean) · [Clock and regularity](../../Migration/GeometricClockRecovery.lean) · [Physical rates](../../Migration/GeometricRateRecovery.lean) · [Comparison by integration](../../Migration/GeometricTraceComparison.lean)

## From short-time uniqueness to the full interval

Each fixed Fourier trajectory satisfies the modal differential equation at every interior time. Its restriction to a later time window satisfies the same integral equation with its actual left-endpoint trace as initial data. The times at which every coefficient agrees form a closed set. At each such time before the final endpoint, short-time uniqueness propagates agreement to a positive interval on the right. Continuous induction gives equality through the final time. [Modal derivatives](../../Migration/RestartTimeWindow.lean) · [Restart at a positive time](../../Migration/RestartWindowFixed.lean) · [Full-interval uniqueness](../../Migration/RestartGlobalUnique.lean)

The initial material curve determines its own arclength labels and initial scale. Applying the three recovery equations up to the shorter native duration proves that the two inverse clocks agree there. Both clocks reach the same final physical time, and each maps the interior to the interior, so their native durations are equal. Continuity of the clock then transfers equality to the physical image at every time. The concrete theorem takes two smooth flows starting at the exact corrected 500-mode curve. The separate migration estimates must still establish the quantitative enclosure along that trajectory. [Concrete initial curve](ReferenceLaunch.md) · [Migration estimates](CertifiedMigration.md)
