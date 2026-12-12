# Launch from the archived curve

At the first time knot the Chebyshev phase equals $\pi$. Write $A$ for the
archived angular field there, including the shift by $\pi$, and $\theta$
for the arclength angle of the initial closed curve. With
$w_n=\max(1,n^2/2048^2)$ the series below converges and satisfies

$$
\sum_{n\in\mathbb Z} w_n |\widehat{\theta-A}(n)|
\le 201\cdot10^{-12}.
$$

The [initial comparison](../../../Migration/FourierWienerInitialJump.lean)
combines the [geometric correction](../../../Migration/FourierWienerLaunchActual.lean)
of at most $2\cdot10^{-10}$ and a rounding contribution of at most
$2\cdot10^{-13}$. The latter uses the original integer Fourier data,
including the zeroth and second derivative masses of the residual.
The [fourth derivative estimate](../../../Migration/FourierLaunchFourthActual.lean)
controls the high frequencies of the geometric correction.

For both halves of the first source slab, the
[immersion estimate](../../../Migration/FourierEarly000Immersion.lean)
uses the full periodic bound from the
[integer square computation](../../../Migration/FourierEarly000Bound.lean).
It applies whenever the first and second derivative errors are bounded
by $1/64$ and $5/2$, respectively. The
[physical quadratic estimate](../../../Migration/FourierLaunchEnergy.lean)
then holds on a positive time interval along any smooth realization
starting from this curve. The duration can depend on the realization.

The [heat integral estimate](../../../Migration/FourierQuarterHeat.lean)
uses the same weight on a time step of width $2^{-45}$ when $K=2048$.
Controlling the nonlinear evolution through this step and then the
remaining slabs is a separate problem. These results alone do not
establish migration.

[Kernel audit and module hashes](FirstLaunchVerification.json)
