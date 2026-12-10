# A finite polynomial estimate for the true radial force

Let \(h\) be a real, smooth \(2\pi\)-periodic profile in the angular
variable \(x=y/m\), with \(m>0\) and \(1+h>0\). Put
\[
 p=m^{-1}h_x,\quad q=m^{-2}h_{xx},\quad
 c=m^{-3}h_{xxx},\quad d=m^{-4}h_{xxxx},\quad
 W=(1+h)^2+p^2 .
\]
The nonlinear force \(N\) is the rational radial right-hand side with
its full linear term \(-d-\tfrac52q-2h\) removed. For a function \(f\)
write \(M_j(f)=\sum_n(1+|n|/m)^j|\widehat f_n|\), using the actual
Fourier integrals on \([0,2\pi]\). Write \(e=M_1(h)\) and
\(H=M_5(h)\). We prove
\[
     e\le 2^{-22}\quad\Longrightarrow\quad M_1(N)\le H/512 .
\]

Set \(D=(1+h)W^4-1\). Multiplication of the exact rational formula
gives \(2(1+D)N=Q\), where \(Q\) has 120 monomials of degree at least
two and \(D\) has 29 monomials of positive degree. In each product
\(\prod_i\partial_y^{j_i}h\), define its excess to be
\(\sum_i (j_i-1)_+\). For a degree \(k\ge1\) product of excess at most
\(a\), the full coefficient estimate is
\[
  M_s\!\left(\prod_i\partial_y^{j_i}h\right)
       \le k^{s+1}M_{s+a+1}(h) e^{k-1}.
\]
Indeed, take the largest of the \(k\) input frequency weights.
Every excess derivative and every output weight can be charged to this
factor. Summing over the possible choices of factor, then grouping
tuples by the actual integer output frequency, proves the estimate.
Fourier inversion and absolute convergence identify those grouped
coefficients with the Fourier integrals of the pointwise product.

The excess in \(Q\) is at most three. That of \(D\) is zero. The finite
rational sums \(\sum_{\alpha}|Q_{\alpha}| k^2(1/8)^{k-2}\) and
\(\sum_{\alpha}|D_{\alpha}| k^2(1/8)^{k-1}\), with \(k=|\alpha|\),
are bounded by 3072 and 128, respectively. Therefore, for
\(0\le e\le 2^{-22}\),
\[
 \begin{aligned}
   M_0(D)&\le128 e,& M_1(D)&\le128 M_2(h),\\
   M_0(Q)&\le3072eM_4(h),& M_1(Q)&\le3072eH .
 \end{aligned}
\]

With \(w_k=1+|k|/m\), the inequality \(w_{k+l}\le w_k+w_l\)
gives \(M_1(DN)\le M_1(D)M_0(N)+M_0(D)M_1(N)\). Also
\(M_0(DN)\le M_0(D)M_0(N)\). The moments of a single spectrum
satisfy \(M_2(h)M_4(h)\le eH\). To see this, symmetrize the double
sum in its two frequency weights \(u,v\). The difference of the two
symmetrized monomials is
\(uv(u-v)^2(u^2+uv+v^2)\ge0\).

Since \(M_0(D)\le1/2\), the pointwise polynomial identity and the
zero-order estimate give \(M_0(N)\le3072eM_4(h)\). At order one they
give
\[
 M_1(N)\le3072eH+2\cdot128\cdot3072 e^2 H\le H/512.
\]
No upper bound on a higher derivative is imposed on the profile.
This closes the nonlinear estimate on each positive smooth radial
slice. Continuing the coordinate from an initially radial material
immersion is a separate spacetime statement.

The Lean theorem `actual_force_small` requires a smooth real periodic
profile whose slope mass on that slice is at most \(2^{-22}\). It derives positivity of the radius
as well as smoothness and periodicity of the rational forcing.
`geometric_radial_length` uses a globally smooth positive radial
representation and the actual normal-velocity equation of the curve
\(R(t)(1+h(\tau(t),y/m))e^{iy}\). With the expanding reference scale,
native clock, and strictly small initial slope mass, it gives the
physical limit \(L(t)^4/t\to 2(2\pi m)^4\). All the force, Fourier,
and time-dissipation estimates used for this implication are derived
within the length project.
