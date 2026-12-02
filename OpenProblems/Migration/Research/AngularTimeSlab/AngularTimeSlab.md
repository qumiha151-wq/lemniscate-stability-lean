# A certified first evolution interval for the positive-gap angle candidate

The initial data are the exact closed winding-zero curve of [ClosedAngleCandidate](../ClosedAngleCandidate/ClosedAngleInput.md). This calculation bounds the angular error of its true free elastic flow on an initial interval. The migration test compares positions at normalized time approximately 0.00112861224. It still requires propagation to that time and a bound for the height.

## Fourier estimates

Use the uniform arclength coordinate and time of [AngularValidation](../AngularValidation/AngularValidation.md). Write \(v=\theta_x,\ w=\theta_{xx}\), and let \(D\) divide the nonconstant Fourier coefficients by \(in\), with zero constant term. The angular equation is
\[
  \theta_\tau=-\theta_{xxxx}+N(\theta),\qquad
  N=-\tfrac52 v^2w+vD(w^2-v^4/2).
\]
For \(h=\ell^4>0\), write \(\beta_j=\max(1,hj^4)\) and on the time interval \([0,h]\) set
\[
  A(z)=\sum_j\sup_\tau |z_j(\tau)|,\qquad
  B(z)=\sum_j\beta_j\sup_\tau |z_j(\tau)|.
\]
Convolution has product bound one in \(A\), as does \(D\) as a linear map. Also \(A(z_x)\le B(z)/\ell\) and \(A(z_{xx})\le B(z)/\ell^2\). The biharmonic Duhamel integral sends \(A\) to \(B\) with norm at most \(h\), since the integral of its positive mode kernel is bounded by both \(h\) and \(1/j^4\) for \(j\ne0\). The homogeneous evolution of initial data has norm at most their initial weighted norm. These facts hold with the time supremum taken **before** summation. [Kernel proof](../../Migration/CartesianSlabKernel.lean) · [Column and derivative inequalities](../../Migration/AngularSchurSlab.lean)

Freeze the linearization at the stored angle centre \(\theta_c\). In the following formulas \(v,w\) refer to the centre alone. Write \(V,W,V_2,V_3\) for upper bounds on the Fourier norms of \(v,w,v^2,v^3\). Define
\[
 a=-5vw+D(w^2-v^4/2),\quad b=-5v^2/2,\qquad
 DN(\theta_c)z=az_x+bz_{xx}+vD(2wz_{xx}-2v^3z_x).
\]
For an input mode \(j\), bound the sum over all output modes by
\[
 G_j=|j|\left(A(a)+2V\sum_{p\ne-j}\frac{|(v^3)_p|}{|p+j|}\right)
       +j^2\left(A(b)+2V\sum_{p\ne-j}\frac{|w_p|}{|p+j|}\right).
\]
This keeps the inverse derivative inside the convolution. The bound follows first for single input modes and then for arbitrary coefficient sequences by summing nonnegative terms. The Duhamel norm of this linearization is at most \(K_0=\sup_j hG_j/\beta_j\). For \(j>J=8192\), use \(j-\deg(v^3)\) and \(j-\deg(w)\) as respective lower bounds on the denominators. For the finite part, the program computes upper bounds on all reciprocal sums by a single full integer convolution for each coefficient array, rounding reciprocals upward on a grid of mesh \(2^{-36}\). Reflection of the absolute coefficient caps covers negative \(j\).

Suppose throughout an error ball we have \(A(\theta_x-v)\le P,\ A(\theta_{xx}-w)\le Q\). The change in \(DN\), applied to any \(z\), has \(A\)-norm bounded by \(a_1A(z_x)+a_2A(z_{xx})\), where
\[
\begin{split}
a_1={}&5(VQ+WP+PQ)+2WQ+Q^2+
 (4V_3P+6V_2P^2+4VP^3+P^4)/2\\
 &+2\{PV_3+(V+P)(3V_2P+3VP^2+P^3)\},\\
a_2={}&\tfrac52(2VP+P^2)+2\{PW+(V+P)Q\}.
\end{split}
\]
Expand the products in \(a,b\) and in \(vD(wz_{xx}-v^3z_x)\), using \(A(Df)\le A(f)\) on the differences. The full Lipschitz constant on this ball for the integrated nonlinearity is at most \(K_0+\ell^3a_1+\ell^2a_2\).

## Residual and identification with the geometric flow

Let \(\widehat\theta\) be a finite real Fourier polynomial in space and a polynomial in \(\sigma=\tau/h\) with initial value \(\theta_c\). The two correcting modes of the exactly closed initial angle have weighted error \(e_0\le 2\cdot10^{-100}\), because both have weight one. For the time-scaled residual
\[
  s\ge A\big(\widehat\theta_\sigma+h\partial_x^4\widehat\theta-hN(\widehat\theta)\big)
\]
and a proposed radius \(r\), take \(P=A(\widehat\theta_x-v)+r/\ell\) and \(Q=A(\widehat\theta_{xx}-w)+r/\ell^2\), or upper bounds for them. The strict inequality \(e_0+s+Kr<r\) gives a contraction of the closed \(B\)-ball of radius \(r\) about the reference. The space of sequences of continuous time functions with finite weighted norm is complete. Real Fourier symmetry is preserved. The same estimates apply on each initial subinterval. The true smooth geometric flow in the angle gauge agrees on this interval by uniqueness. Equivalently, smoothness gives continuity of the running \(B\)-norm by uniform coefficient decay on compact smooth intervals, so the strict inequality prevents a first exit. The bound on the scale equation below prevents a finite-time loss of normalized coordinates.

The linear predictor uses \(\widehat\theta=\theta_c+\tau(-\partial_x^4\theta_c+N(\theta_c))\). Its residual is bounded by expanding \(N\) around its frozen derivative, with the preceding product estimates. The higher-order verifier instead projects each new Taylor coefficient onto \(|j|\le M\) after exact convolution. Those coefficients define the reference polynomial. For each order below its time degree \(d\), the retained residual coefficients cancel by construction and every discarded spatial coefficient is counted. At orders \(d\) through \(5d\) all spatial coefficients are counted. Summing the coefficient caps in space and polynomial degree bounds the full residual on \(0\le\sigma\le1\), including the tail up to \(5\max(M,500)\). The numerical implementation uses outward Arb balls, exact rational comparisons and exact integer convolution for the reciprocal sums.

The physical clock satisfies \(dt/d\tau=\rho^4\) and \((\log\rho)'=-\langle w^2\rangle+\langle v^4\rangle/2\), with \(\rho(0)=8\). Hence at \(\tau=h\) the physical time is at least \(8^4h(1-4h[(W+Q)^2+(V+P)^4/2])\), by \(e^{-x}\ge1-x\).

The figures and reproduction commands are in [Results](Results.md). All candidate-specific interval arithmetic is checked externally. The two Lean files linked above verify the reusable linear estimates.
