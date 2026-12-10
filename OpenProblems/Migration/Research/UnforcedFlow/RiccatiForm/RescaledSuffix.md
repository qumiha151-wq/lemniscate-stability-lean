# Seven complete Fourier matrices and the effect of changing circumference

For every source interval from 220 through 226, Lean verifies the three entries of the Riccati matrix from its archived Fourier coefficients. For each interval and all time and space phases, the smallest eigenvalue is at least the numerator in the table divided by $10^{12}$. The corresponding integrated quadratic-form estimate holds on that source's full spatial period for twice differentiable periodic variations with continuous second derivative and periodic first derivative.

| Source interval | Matrix lower bound, numerator | Estimate selected by the physical table |
| --- | ---: | --- |
| 220 | 3349977617 | Universal |
| 221 | 23803213624 | Riccati |
| 222 | 21337779418 | Riccati |
| 223 | −4263508153 | Universal |
| 224 | 20100937703 | Riccati |
| 225 | 24400699379 | Riccati |
| 226 | 24520525891 | Riccati |

The seven-source theorem switches to the individual charge inside the integral. Its common pointwise matrix lower bound, taken over all seven sources, is $-4263508153/10^{12}$. [Source 221](../../../Migration/FourierSpectrum221.lean) · [Source 222](../../../Migration/FourierSpectrum222.lean) · [Full seven-source theorem](../../../Migration/FourierVerified220to226.lean) · [Physical selection](../../../Migration/FourierPhysicalChoices.lean)

For physical half-intervals 448 through 453, consider a uniform-speed immersion of speed $\rho>0$ parametrized on the angle circle of length $2\pi$. Its circumference is $2\pi\rho$. If the reference source has clock $c$ and period $L$, then $cL=2\pi$. Put $a=\rho c$. The proof requires the first three angular derivatives of the tangent angle, multiplied respectively by $c,c^2,c^3$ and evaluated at $cy$, to differ from the three archived fields by at most $10^{-5}$ for $0\le y\le L$.

Under that hypothesis, the bound applies on the immersion's actual arclength interval $[0,2\pi\rho]$. The intrinsic quadratic form uses the curvature and its first two arclength derivatives and carries the factor $a^4$. The squared first derivative of the variation carries the factor $a^2$ in the margin term. After all four physical charges the margin is at least $8733209337/10^{12}$. Establishing the required angular derivative errors for an evolving immersion is a separate step. [Metric rescaling](../../../Migration/FourierPhysicalMetric.lean) · [Immersion and its intrinsic curvature](../../../Migration/FourierImmersionDilation.lean) · [Verification records](RescaledSuffixVerification.json)
