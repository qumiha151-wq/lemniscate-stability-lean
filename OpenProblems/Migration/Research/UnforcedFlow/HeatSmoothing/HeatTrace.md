# Explicit smoothing in the angular coordinate

On the circle of period $2\pi$, give arclength measure total mass one. Let $S_t$ denote the Fourier multiplier $e^{-t k^4}$. For any $f\in L^2$, integer $m\ge0$, and $0<t\le1$, the differentiated Fourier series represents a continuous function and satisfies

$$\|\partial_x^m S_t f\|_\infty\le h_m t^{-(2m+1)/8}\|f\|_2.$$

Write $u=(2m+1)/4$. The admissible constant in `angular_heat_power_bound` is

$$h_m=\sqrt{2\big[2^{-u}\Gamma(u)/4+(m/4)^{m/2}e^{-m/2}\big]},$$

with $0^0=1$. For orders 1, 2 and 3 this is the expression enclosed by `heat_infty` in the migration calculation. For order zero that calculation adds 1 under the square root, so its choice is also admissible.

For a continuous nonnegative unimodal profile $f$ with peak at $c$, the finite sum through $N$ is bounded by its integral on $[0,N]$ plus $f(c)$. Indeed, the two functions $f(\min(x,c))$ and $f(\max(x,c))$ are respectively increasing and decreasing in the weak sense. Their sum is $f(x)+f(c)$. Compare the left endpoint sum of the first and the right endpoint sum of the second with their integrals. The endpoint correction is bounded by $f(c)$. The infinite series estimate follows by convergence. [Discrete sum comparison](../../../Migration/BiharmonicUnimodal.lean)

Apply this estimate to $x^{2m}e^{-2tx^4}$ for $x\ge0$. Its maximum occurs at $x=(m/(4t))^{1/4}$. Its integral is $2^{-u}\Gamma(u)t^{-u}/4$. Summing both signs bounds the squared norm of the Fourier multiplier. Cauchy–Schwarz gives the asserted bound on the continuous Fourier series. [Location and value of the maximum](../../../Migration/BiharmonicTraceProfile.lean) · [Circle operator](../../../Migration/BiharmonicTraceBound.lean)

The Fourier series of order $m+1$ differentiates the series of order $m$ at every real angle. The proof bounds the derivative of each Fourier term by a summable sequence independent of the angle. Consequently the same estimate bounds the ordinary $m$th derivative of the periodic lift of $S_t f$ at every point. [Repeated angular derivatives](../../../Migration/BiharmonicAngularDerivative.lean)

This estimate supplies the homogeneous Fourier kernel in the $L^2$ to uniform-norm part of the Jacobi smoothing calculation. The propagation along the moving curve additionally uses the time convolution, variable coefficient, and geometric estimates. [Jacobi smoothing on the physical windows](../UnforcedTube.md) · [Kernel verification](HeatTraceVerification.json)
