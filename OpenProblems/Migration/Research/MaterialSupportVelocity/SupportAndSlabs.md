# Initial support velocities and a Cartesian enclosure for a closed migration candidate

Consider the exact closed immersion given by the [rational Fourier input](candidate.json). Write \(Y\) for its vertical coordinate, with the constant fixed by zero average in the supplied material parameter. Its highest and lowest points are both unique and nondegenerate. Their heights \(H(t)\) and \(h(t)\) along the genuine free elastic flow obey the following bounds at the initial time.

| Quantity | Rigorous interval |
|---|---|
| \(H(0)\) | \([0.26679078,0.26679706]\) |
| \(h(0)\) | \([-0.32522901,-0.32522274]\) |
| \(H'(0+)\) | \([5920.2499,6282.0999]\) |
| \(h'(0+)\) | \([221.6722,265.2636]\) |

Both supports initially rise. The width initially increases at a rate greater than \(5654\). For fixed later time \(T\), the upward separation \(h(T)-H(t)\) strictly decreases when the early time \(t\) moves a sufficiently small distance forward from zero. This identifies one obstruction for this particular initial curve. The sign of \(h(T)-H(0)\) at the proposed later time near 22 remains uncertified. [Support enclosures](initial_support_velocity.json) · [Miura–Wheeler, §1.2](https://arxiv.org/html/2404.12619v3#S1.SS2)

## Extrema in the actual material parameter

Let \(X=(x,y)\), \(p=X_u,\ q=X_{uu},\ r=X_{uuu},\ s=X_{uuuu}\). At a vertical support, \(p_y=0\) and \(p_x\ne0\). The actual normal velocity \(-FN\), \(F=k_{ss}+k^3/2\) in arclength notation, has vertical component
\[
 \frac{-2p_x^2s_y+12p_xq_xr_y+(8p_xr_x-30q_x^2+5q_y^2)q_y}{2p_x^6}.
\]
This formula holds for either orientation. It follows by differentiating \(X_u=gT,\ T_u=gkN,\ N_u=-gkT\) three times, with \(g=|X_u|\). It is verified in Lean using the position-defined curvature and force. A tangential velocity has zero vertical component at such a point. [MaterialSupportVelocity.lean](../../Migration/MaterialSupportVelocity.lean)

The supplied velocity has zero mean and a positive speed verified below. Its periodic primitive gives the curve. The support verifier encloses all heights on a uniform mesh of 65536 nodes by an Arb inverse DFT. Both global supports are attained. The closest node to any support differs in height by at most \(\tfrac12\|Y_{uu}\|_\infty(\pi/65536)^2\), since \(Y_u=0\) there. The coefficient sum gives the required global derivative bound. Four mesh cells remain possible for the maximum and three for the minimum. On each, Taylor expansion about its center, using a global Fourier bound on the fifth derivative of each velocity jet's expansion, excludes cells where \(Y_u\) has strict sign. The remaining maximum cell has index 33112, the minimum cell 26514, starting the mesh at zero. Inside the former \(Y_{uu}<-347\) and inside the latter \(Y_{uu}>411\). There is at most one critical point per surviving cell. Substitution of its interval jets gives the table. Compactness, the unique initial global extremum and the implicit function theorem identify its local continuation with the global extremum for sufficiently short times. Differentiation gives the tabulated physical velocities. [Interval verifier](support_velocity.py)

## A direct time-slab estimate

The following estimate works in the original material coordinate without inverting arclength. Normalize the initial position by dividing by its supplied scale 8 and divide physical time by \(8^4\). In this paragraph \(p,q,r,s\) are derivatives of the normalized position. Set \(d=p\cdot p,\ c=p\cdot q,\ e=q\cdot q+p\cdot r,\ b=\det(p,q)\). Use the local velocity
\[
 G(X)=-d^{-2}s+6cd^{-3}r+
 \left(4ed^{-3}-19c^2d^{-4}-\tfrac32 b^2d^{-4}\right)q .
\]
Its projection onto the normal equals the free elastic velocity. Indeed \(k=b/d^{3/2}\), \(q\cdot N=dk\), and the normal component of \(\partial_s^4X\), now with \(s\) denoting arclength, is \(k_{ss}-k^3\). In material coordinates the coefficients of \(X_{uuuu},X_{uuu},X_{uu}\) in \(\partial_s^4 X\) are \(d^{-2},-6cd^{-3},19c^2d^{-4}-4ed^{-3}\). The omitted term is parallel to \(p\). Smooth tangential reparametrization therefore gives a pure-normal solution with the same time-slice images.

Fix \(h=\ell^4,\ a=32769/32768\). For a Fourier series \(v\) on \([0,h]\), define
\[
 A(v)=\sum_n a^{|n|}\sup_t |v_n(t)|,\qquad
 B(v)=\sum_n a^{|n|}\max(1,h n^4)\sup_t|v_n(t)|.
\]
The spaces with continuous coefficient functions are complete, and \(A(vw)\le A(v)A(w)\). Real and imaginary parts and conjugation have operator norm at most one. For \(0\le j\le4\), \(A(\partial_u^jv)\le\ell^{-j}B(v)\) since \(|\ell n|^j\le\max(1,|\ell n|^4)\). The Duhamel operator for the biharmonic equation maps \(A\) to \(B\) with norm at most \(h\). In fact, at each mode the integral of the positive exponential kernel is at most \(h\), and for \(n\ne0\) it is also at most \(1/n^4\). This bound retains the constant mode, which carries translation. [Kernel-verified multiplier bound](../../Migration/CartesianSlabKernel.lean)

Write \(X=\widehat X+z\), where \(\widehat X\) is a finite Fourier reference. For a zero initial error and a ball \(B(z)\le hM\), the four successive derivative errors are bounded in \(A\) by \(\ell^3M,\ell^2M,\ell M,M\). Let \(P,Q,R\) be the resulting upper bounds on the first three derivatives of \(X\) and let \(D\) bound \(A(d-1)<1\) in that ball. Write \(I=(1-D)^{-1}\). A Neumann series gives \(A(d^{-j})\le I^j\), \(A(1-d^{-2})\le I^2-1\). With input metric \(B(z_1-z_2)/h\), Lipschitz bounds for \(d,c,b,e\) are respectively
\[
 2P\ell^3,\quad Q\ell^3+P\ell^2,\quad Q\ell^3+P\ell^2,\quad
 2Q\ell^2+R\ell^3+P\ell .
\]
The coefficient \(d^{-j}\) has Lipschitz bound \(j I^{j+1}\operatorname{Lip}(d)\) by factoring the difference of two inverse powers. For the right side of the error equation add \(z_{uuuu}\) to \(G(\widehat X+z)-\widehat X_t\). Its leading term is \((1-d^{-2})z_{uuuu}\). The product inequality gives the Lipschitz constant \(K\) implemented in the [rational verifier](first_slab.py). If the residual at zero has \(A\)-norm at most \(F_0\) and \(F_0/M+K<1\), the contraction maps the entire closed ball into itself. Its fixed point satisfies \(B(z)\le h F_0/(1-K)\). For nonzero initial error one adds \(B(z(0))/h\) to the residual bound, interpreting the initial coefficients as constant functions for the norm. This follows from contraction of the diagonal free semigroup.

For the present replay \(\widehat X=X(0)\). The [exact integer convolution](velocity_data.py) bounds the coefficients of \(d-1,\ c=d_u/2,\ e=d_{uu}/2,\ b\) without discarding cancellations. In particular \(A(d(0)-1)\le1937/10^6\). The bounds use outward integer square roots for coefficient moduli and upward rounding of the exponential Fourier weights. The [slab certificate](first_slab.json) gives \(\ell=13/10^6,\ M=8\cdot10^9,\ K<0.792,\ F_0/M+K<0.960\), and \(D<0.00236\). The resulting positive physical interval has length exactly \(28561/244140625000000000000\). At every time in it, each material position in this gauge remains within \(1.47\cdot10^{-9}\) of its initial physical position. This also bounds the Hausdorff displacement of the pure-normal time slices. The interval is much shorter than the proposed migration time.

The exponential spatial weight gives all spatial derivatives in every smaller strip. The mild equation yields a continuous first time derivative there by differentiating its mode integrals; uniform summability follows from the fourth-derivative bound. Iterating the explicit differential equation on successively smaller strips gives smoothness in time and space. The bound on \(d-1\) keeps the curve immersed, and an ordinary differential equation for the tangential reparametrization gives the geometric free elastic flow.

## Reproduction and verification scope

Run \(\texttt{python support_velocity.py candidate.json}\) with python-flint 0.9.0 to reproduce the support enclosures. Run \(\texttt{python first_slab.py candidate.json}\) with standard Python to reproduce the rational slab comparison. The branch contains two checked Lean modules for the actual material support velocity and the integrated Fourier multiplier. The DFT enclosures, concrete Fourier data, Banach-space assembly and differentiation of moving extrema use the linked programs and written arguments. The general question of strict migration of a complete closed curve remains open.

