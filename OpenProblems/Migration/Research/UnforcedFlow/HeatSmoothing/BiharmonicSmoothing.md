# Periodic biharmonic smoothing for the migration comparison

For every $L^2$ function $f$ on a circle of period $P>0$, with the Haar measure of total mass one, and for every $t>0$, the second spatial derivative of the biharmonic evolution is specified by its Fourier coefficients,

$$
\widehat g(n)=-\xi_n^2 e^{-t\xi_n^4}\widehat f(n), \qquad
\xi_n=2\pi n/P .
$$

The Lean theorem constructs this $L^2$ function through the Hilbert basis of the circle and proves $\|g\|_2\le 0.43\,t^{-1/2}\|f\|_2$. The scalar inequality follows from $2u\le e^{2u-1}$ with $u=t\xi_n^4$, and $e\ge65/24$. This is the constant used in the Duhamel estimate for the second derivative of a normal Jacobi field. [Multiplier and actual circle operator](../../../Migration/BiharmonicCircle.lean)

For any function with weak first and second derivatives given by the respective Fourier multipliers, Parseval and Cauchy–Schwarz give $\|f'\|_2^2\le\|f\|_2\|f''\|_2$. In particular $2r\|f'\|_2\le\|f\|_2+r^2\|f''\|_2$ for all $r\ge0$. This gives the first derivative bound at any age of a restarted flow. [Interpolation on the normalized circle](../../../Migration/BiharmonicInterpolation.lean)

On the period-$2\pi$ coordinate, for every spatial order $m\ge0$ and every $t>0$, the sequence $(in)^m e^{-t n^4}$ belongs to $\ell^2(\mathbb Z)$. Its products with the Fourier coefficients of $f$ give a series converging in the space of continuous functions with the uniform norm. The supremum of the resulting function is at most the sequence's $\ell^2$ norm times $\|f\|_2$. These represent all the differentiated heat series used for the geometric estimates, including orders zero through three. The further explicit bounds for the multiplier norms and the time convolution estimates on each window are provided by the separate comparison proof. [Uniform Fourier convergence](../../../Migration/BiharmonicUniform.lean) · [Jacobi smoothing on the reference windows](../UnforcedTube.md) · [Kernel audit](HeatVerification.json)
