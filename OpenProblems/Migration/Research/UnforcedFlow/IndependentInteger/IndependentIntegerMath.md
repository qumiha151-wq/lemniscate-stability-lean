# Independent fixed-point verification of the corrected angular residual

The second verification uses exact integer spatial polynomial multiplication for every one of the 454 corrected subintervals. Starting from the two archived Fourier–Chebyshev layers, it constructs a common integer numerator and a power-of-two denominator for every real and imaginary coefficient. The first two time coefficients are constructed exactly from the two endpoints and the stored higher modes before the layers are added. Neither a native double-double kernel nor a floating-point FFT is called in this residual calculation.

Let \(K\) be the spatial cutoff, \(p\) the time degree and \(F=2^{168}\). The rolling finite fixed-point polynomial has integer coefficients representing multiples of \(1/F\). At each of the \(5p+1\) Gauss–Legendre nodes, Arb encloses each Chebyshev value and its derivative. It chooses an integer \(m\) with proved absolute error below \(2/F\) between the weight and \(m/F\). The Fourier polynomial of the angle and its time derivative are evaluated by exact linear combinations followed by coordinatewise floor division. Write \(M=\sum_l\|\Theta_l\|_W\), using the sum of absolute real and imaginary components to bound the Wiener norm. Each of these two evaluated polynomials incurs Wiener error at most

\[
 e=2M/F + 2(2K+1)/F .
\]

Spatial derivatives use the integer mode multiplier exactly. For the true derivative fields put \(V\ge\|v\|_W\) and \(W\ge\|w\|_W\), and let \(t_m=2(2m+1)/F\). Then \(e_v=Ke\) and \(e_w=K^2e\) bound the Wiener errors of the discrete derivative inputs. Squaring \(v\), constructing \(H=w^2-v^4/2\), dividing every nonzero mode by its signed spatial frequency, and constructing \(N=-5v^2w/2+vDH\) have the following successive error bounds:

\[
 \begin{split}
 e_2&=(2V+e_v)e_v+t_{2K},\\
 e_H&=(2W+e_w)e_w+(2V^2+e_2)e_2/2+t_{4K},\\
 e_D&=e_H+t_{4K},\\
 e_N&=\tfrac52[(V^2+e_2)e_w+We_2]+e_v(W^2+V^4/2)+(V+e_v)e_D+t_{5K}.
 \end{split}
\]

These bounds use the Wiener algebra product inequality, the multiplier bound one for the mean-zero periodic primitive, and the fact that flooring each complex output component contributes at most two integer units per mode. The normalized residual \(2\partial_\xi\Theta+h(\partial_x^4\Theta-N)\) therefore incurs Wiener error at most \(2e+h(K^4e+e_N)\) at each quadrature node. Here \(\xi\) is the local Chebyshev variable and \(h\) is the exact rational subinterval duration. The final subtraction is performed with exact integer numerators. Conversion of those final residuals to binary64 for squared-norm accumulation only involves numbers at the residual scale. The code inflates positive numerical reductions and their square roots. It doubles the absolute arithmetic allowance to cover reconstructing both signs of the *true* Fourier frequencies from computed positive-frequency residuals even when coordinate flooring perturbs conjugate symmetry.

The square norm of each exact residual band is a polynomial in time of degree at most \(10p\). Positive Gauss–Legendre quadrature on \(5p+1\) nodes integrates it exactly. The implementation encloses the weights with Arb and applies the triangle inequality in the weighted Hilbert space of sampled residuals. The same calculation is performed on disjoint Fourier bands, followed by the two spatial integrations by parts from UnforcedTube.md. This determines independent direct-normal and closure source bounds on each subinterval. Their integrated and time-uniform values are passed through the same geometric comparison from the closed reference to the restarted unforced flows.

The assembly checks the binary64 norm reduction on the actual numerical ranges. Each $h$ is rational, $0<h<1$, with denominator at most $2^{84}$. The fixed-point residual at a node is obtained by dividing an integer by $2^{168}\operatorname{den}(h)$, so any nonzero component has magnitude at least $2^{-252}$. The 81 normalized quadrature weights all exceed $2^{-20}$ by direct Arb evaluation. Even the square of the smallest nonzero component times the smallest weight exceeds $2^{-525}$. No nonzero term underflows. The separately verified Wiener majorants for the time derivative, linear and nonlinear terms are below $10^{35}$ and the additive error is below one. Consequently the fixed-point numerator converted to binary64 has magnitude below $2^{374}$, and all squares and sums in the norm reduction are also in range. For $K\le7328$, each band uses at most $5K+1=36641$ nonnegative modal contributions after at most 81 terms per mode. Even sequential binary64 sums have relative error bounded by $n2^{-53}/(1-n2^{-53})$ per sum. The final zero-mode adjustment $2S-S_0$ is at least $S$, so it amplifies the accumulated relative error by at most three. Including conversion, weights, products, square roots and output inflation leaves the implemented $10^{-8}$ upward guard sufficient.

The three workers write disjoint interval ranges. The assembly step checks the SHA-256 of both original coefficient archives for every pair, checks that every band has the expected frequency endpoints, compares all observed band sizes to the two arithmetic envelopes, and runs the geometric calculation in an independent directory.
