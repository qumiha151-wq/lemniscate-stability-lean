# The initial curve of the migrating example

Let \(x\) range over \([0,2\pi]\), with endpoints identified. The file [initial_angle_coefficients.txt](initial_angle_coefficients.txt) gives the integer cosine and sine numerators \(C_k,S_k\) in increasing order of \(k=1,\ldots,500\). The exact real angle is

\[
 \theta(x)=\frac{110290786044583+\sum_{k=1}^{500}(C_k\cos(kx)+S_k\sin(kx))}{70368744177664}
 +\frac{113680087014457274194441}{40564819207303340847894502572032}\sin x
 +\frac{69782410448738776397108433}{10384593717069655257060992658440192}\cos(24x).
\]

All coefficients in this formula are rational. The two last summands account for the only Fourier components that differ from the base numerator table. They include both dyadic layers of the certified initial angle.

Set \(T(x)=(\cos\theta(x),\sin\theta(x))\). For a vector-valued function \(f\) let \(\langle f\rangle=(2\pi)^{-1}\int_0^{2\pi}f(u)\,du\). Form

\[
 P(x)=\int_0^x T(u)\,du-x\langle T\rangle,\qquad
 Y_0(x)=8\{P(x)-\langle P\rangle\}.
\]

These integrals specify the curve exactly. Its derivative is \(8(T-\langle T\rangle)\) and \(|\langle T\rangle|<3.076\times10^{-33}\). Thus the curve is smooth, regular and exactly closed. The factor 8 fixes the physical scale and the mean position of \(Y_0\) is zero.

For the upper-to-lower half-plane statement in the paper, the actual initial immersion is

\[
 X_0(x)=\bigl(-Y_{0,1}(x),\;9/40-Y_{0,2}(x)\bigr).
\]

Its lowest initial height is above 0.00350. Its free elastic flow has highest height below −0.00733 at a physical time between 23.3373 and 23.7983. The statement and the computational proof are given in [CertifiedMigration.md](CertifiedMigration.md).

The accompanying [initial_curve.py](initial_curve.py) reads just the coefficient table using the Python standard library. It provides exact rational angle coefficients and, for plotting, numerical samples of this initial immersion by periodic trapezoidal integration. Running `python initial_curve.py --samples 4096` writes three tab-separated columns to standard output: the parameter and the two physical coordinates. Increasing the sample count refines the displayed curve.
