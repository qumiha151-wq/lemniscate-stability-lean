# Integrated scale, vertical center and minimum height

For the angular path in [WholePathValidation.md](WholePathValidation.md), integrate its scale and vertical center continuously from \(\rho(0)=8,\ C_y(0)=0\). At the final time the minimum over the entire spatial circle belongs to
\[
 [0.236848929233727923,\ 0.236849532530290176].
\]
The rigorously closed initial curve has maximum height at most \(0.221498412084\). The integrated reference therefore has final minimum more than \(0.0153505171497\) above that initial maximum. The initial condition is the closed root described in the [ClosedAngleCandidate certificate](../ClosedAngleCandidate/ClosedAngleInput.md). The strict separation of the actual flowing curves still requires control of the nonlinear angular evolution.

For the prescribed real angle \(\theta\), write \(v=\theta_x,\ w=\theta_{xx},\ H=w^2-v^4/2,\ U=DH-vw\). Here \(D\) is the zero-mean periodic primitive and \(\langle\cdot\rangle\) is the spatial average. The continuously integrated quantities solve
\[
 \ell_*'=-\langle H\rangle,\qquad
 C_*'=8e^{\ell_*}\langle U\sin\theta\rangle.
\]
Asterisks refer to the lift of this angular reference. The corresponding vertical position is \(C_*+8e^{\ell_*}D(\sin\theta)\).

## Scalar defects

Let \(\widehat\ell,\widehat C\) be the stored scalar polynomials and set \(R_C=\widehat C'-8e^{\widehat\ell}\langle U\sin\theta\rangle\). On all 227 intervals the certified sum of the time integrals of \(|R_C|\) is at most \(71659685975367129/10^{25}\). The previously verified log-scale defect is at most \(44019842492336932/10^{25}\).

The function \(G=h R_C\) on an interval of width \(h\) is analytic in its normalized time coordinate. On a Bernstein ellipse of parameter \(e^\eta\), the verifier uses \(|T_j|\le\cosh(j\eta)\), \(|\operatorname{Im}T_j|\le\sinh(j\eta)\), and \(|T_j'|\le j^2\cosh(j\eta)\). The angular coefficients at each time-Chebyshev degree give a real field on the real spatial circle. Therefore \(|\sin\theta|\le\exp(\sum_j\|\theta_j\|_W\sinh(j\eta))\) on this ellipse. Bounds on the derivative fields and on \(\widehat\ell,\widehat C'\) give an Arb upper bound \(M\) for \(|G|\). The averaging quadrature error for \(G^2\) using \(q\) positive Gauss鈥揕egendre nodes is at most
\[
  \frac{4 M^2 e^{-2q\eta}}{1-e^{-\eta}} .
\]
Indeed the two averaging operators agree on polynomials of degree \(2q-1\), and their difference applied to each Chebyshev polynomial has magnitude at most two. The degree tail of \(G^2\) follows from its analytic bound. The verifier selects the ellipse and node count so this squared error is at most \(10^{-56}\).

On the real time line, spatial Fourier coefficients decay on a strip of height \(\sigma\). In particular, \(|\operatorname{Im}\theta(x+iy)|\le 2\sum_{k>0}|\theta_k|\sinh(k\sigma)\) there. If the scaled integrand has strip bound \(M_x\), the \(N\)-point discrete average differs from its continuous average by at most \(2M_xe^{-N\sigma}/(1-e^{-N\sigma})\). The selected spatial grids make this error at most \(10^{-25}\), and \(N>8m\) includes the entire polynomial defining \(H\). The real sine evaluations use a certified half-\(\pi\) range reduction, explicit degree-18/19 cosine and sine polynomials and a rounding allowance. The binary64 arithmetic conditions and transform bounds are described in [WholePathValidation.md](WholePathValidation.md). The stored values round each slab bound upward to an integer with denominator \(10^{25}\).

The total log-scale error, including interface jumps, is below \(4.401992\times10^{-9}\). The reference center's total variation is below \(1.104085895\), using \(\int_{-1}^{1}|T'_j(s)|\,ds=2j\). If \(d_\ell\) denotes the log-scale error bound, the center difference is bounded above by the sum of its jumps, its integrated defect, and \((e^{d_\ell}-1)\) times the sum of its variation and its integrated defect. The resulting error is below \(1.202616\times10^{-8}\). The error from multiplying the terminal primitive by the scale is below \(8.094697\times10^{-8}\), using \(\|D\|_{\infty\to\infty}\le2\) from the periodic primitive kernel.

## Continuous spatial minimum

The angular coefficients on the last time endpoint are exact dyadics of degree 97. The checker reconstructs \(D(\sin\theta)\) on 32768 nodes, encloses the full Fourier tail and its aliases on a complex strip, and includes the transform arithmetic. The primitive sends a Fourier \(\ell^2\) uncertainty to a uniform error with factor at most \((\sum_{k\ne0} k^{-2})^{1/2}<2\). At a spatial minimum, the first derivative vanishes. Taylor's formula bounds the gap to the nearest node by \(\rho\|\theta_x\|_\infty(\pi/N)^2/2\) for the stored-scale polynomial reconstruction. The total scalar and Fourier allowances bound its distance from the continuously integrated lift. The record `exact_lift.json` rounds the lower endpoint down and the upper endpoint up to denominator \(10^{18}\).

Run `python replay_height.py` in this directory to verify the existing 227-row record and reconstruct the terminal bound. The command `python replay_height.py --recompute` also re-evaluates the full nonlinear center quadrature. It uses the same path chunks and dependencies as the angular residual study.

