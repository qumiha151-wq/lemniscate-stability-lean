# Time evolution of the positive and negative frequency bands of the tangent

Use fractional arclength on the circle of period one, and the energies \(E,D,J,U\) in [the tangent variation formula](TangentTailTimeAction.md). Choose a fixed smooth nonnegative dyadic partition of unity \(\psi(\omega/N)\) for \(\omega>0\), supported on \(1/2\le\omega/N\le2\), where \(N\) ranges over powers of two. Write
\[
 h_{N,\sigma}(t)=\sum_{\sigma\omega_n>0}|\omega_n|\,\psi(\sigma\omega_n/N)|c_n(t)|^2,\qquad \sigma=\pm1 .
\]
On any individual smooth global closed free elastic flow one has
\[
 \sum_{N,\sigma}|\dot h_{N,\sigma}|\le C\sqrt{DJ},\qquad
 \lim_{W\to\infty}\int_0^\infty
     \left(\sum_{N\ge W,\sigma}|\dot h_{N,\sigma}|\right)^{3/2}\,dt=0 . \tag{1}
\]
This estimates transfer within each sign even when the two signed transfers cancel in an unsigned band.

## A uniform estimate for sums of real band symbols

For a finite set of bands, let \(A=\sum_N N A_N\). Each \(A_N\) has a real symbol \(m_N(\omega/N)\), vanishing outside \(1/2\le|\omega/N|\le2\), with uniform smooth bounds. In particular one may take an independent real coefficient of absolute value at most one on each of the two signs and each band of the partition above. Recall that \(K=Lk\), \(T_u=iKT\), and the periodic real primitive \(C_A\) is determined by
\[
 (C_A)_u=-\operatorname{Re}(\overline T (AT)_u),\qquad
 \int C_A=-\int \operatorname{Re}(\overline T AT).
\]
We prove \(\|C_A\|_4\le C\|K\|_4\) uniformly over those choices.

Write \(T(x)=e^{i\theta(x)}\) on the real line, where \(\theta' =K\) and \(\theta(x+1)=\theta(x)+2\pi m\). Let \(j_N\) be the real-line kernel of \(A_N\) before periodization. All its moments vanish since the symbol is zero in a neighborhood of zero. Define
\[
 b_N(x)=\operatorname{Re}\int_{\mathbb R} i j_N(z)\theta(x-z)\,dz,\qquad
 R_N=C_{A_N}+b_N .
\]
The function \(b_N\) is periodic of mean zero because the affine part of the lift integrates to zero. Set \(P(x)=\mathcal M(|K|)(x)\), the centered Hardy–Littlewood maximal function of the periodically extended \(|K|\), allowing all radii. Allowing radii above one adds at most a constant times the mean. We claim
\[
 |C_{A_N}(x)|\le C,\qquad
 |R_N(x)|\le C N^{-2}\big(P(x)^2+\|K\|_2^2\big). \tag{2}
\]
The first bound follows from the interval cancellation proved in the companion note. For the second put \(q(d)=e^{id}-1-id\). Then \(q(-d)=\overline{q(d)}\) and \(|q(d)|\le 3d^2\) for every real \(d\). With \(d=\theta(x-z)-\theta(x)\), differentiating the convolution gives \(R_N'=-\operatorname{Re}\int j_N'(z)q(d)\,dz\). In the mean of \(R_N\) one obtains \(-\operatorname{Re}\int_0^1\int j_N(z)q(d)\,dz\,dx\). Indeed \(\int_0^1d\,dx=-2\pi m z\), and the zeroth and first moments of \(j_N\) vanish. The inequality \(|d|\le2|z|P(x)\) bounds this mean by \(CN^{-2}\int P^2\).

To bound \(R_N(x)-R_N(y)\), integrate \(R_N'\) over the directed circular interval from \(y\) to \(x\). Exchanging \((v,z)\) with \((v-z,-z)\) modulo one in the first variable changes the sign of the real integrand because \(j_N'(-z)=-\overline{j_N'(z)}\). The phase difference uses both lifts shifted together, so this exchange is valid for every winding number. Only pairs with exactly one endpoint in the interval contribute. For each such pair the segment of real length \(|z|\) joins the two points through a lift of \(e=x\) or \(e=y\). For fixed \(z,e\), the possible \(v\) cover measure at most \(\min(1,2|z|)\) in one period. On those pairs, \(|d|\le2|z|P(e)\). The kernel bound \(\int_{\mathbb R}|z|^3|j_N'(z)|\,dz\le CN^{-2}\) yields an oscillation bound \(CN^{-2}(P(x)^2+P(y)^2)\). Average in \(y\) and apply \(\|P\|_2\le C\|K\|_2\) to obtain (2).

For each \(x\) split the finite sum at \(Q(x)=P(x)+\|K\|_2\), which is positive for a closed immersion. The terms \(N\le Q\) contribute at most \(CQ\) using (2). The sum of \(N|R_N(x)|\) for \(N>Q\) is also at most \(CQ\). It remains to bound the high partial sum of the linear parts \(Nb_N(x)\). On nonzero frequencies it is the real part of the multiplier on \(K\) with symbol
\[
 \sum_{N>Q(x)} a_N(\omega),\qquad a_N(\omega)=(N/\omega)m_N(\omega/N).
\]
Affine inputs and the zero mode make no contribution. Let \(S\) be the multiplier with the full finite sum \(\sum_N a_N\). Its symbol is bounded and has uniformly bounded total variation on each positive or negative dyadic interval, by bounded overlap and the uniform bounds for the first symbol derivatives. Hence \(\|SK\|_4\le C\|K\|_4\) by the periodic Marcinkiewicz multiplier theorem. [Marcinkiewicz, Studia Mathematica 8 (1939)](https://doi.org/10.4064/sm-8-1-78-91)

The same estimate holds for the supremum of all high partial sums. In fact for \(2^j\le Q<2^{j+1}\) choose a fixed smooth low-pass multiplier \(P_j\) with symbol one on \(|\omega|\le 2^j\) and zero on \(|\omega|\ge 2^{j+1}\). The high partial sum differs from \((1-P_j)SK\) in a bounded number of neighboring bands. The rescaled error symbols have uniformly bounded derivatives of every fixed order, and their kernels are bounded by periodized \(C 2^j(1+2^j|z|)^{-2}\). Their outputs are bounded by \(C P(x)\), by summing over concentric annuli. The same kernel estimate gives \(|P_jSK(x)|\le C\mathcal M(|SK|)(x)\). Boundedness of the maximal function in \(L^4\) now proves the required partial-sum bound uniformly in \(j\) and in the choice of \(Q(x)\). Together with (2) this proves \(\|C_A\|_4\le C\|K\|_4\).

## Consequences for the physical flow

Parseval and the band overlap give \(\|(AT)_u\|_2\le C\|T_{uu}\|_2\). Hölder and the primitive estimate give \(\|K C_A\|_2\le C\|K\|_4^2\). The exact variation formula, \(\|T_{uu}\|_2^2=L^3J\), and \(\int_0^1 F^2=D/L\) prove \(|\partial_t S_A|\le C\sqrt{DJ}\). Choose each coefficient to be the sign of \(\dot h_{N,\sigma}\) on the slice in question, holding it fixed when taking the derivative. Increasing the finite set gives the first estimate of (1). On each compact time interval the Fourier coefficients of \(T,T_t\) decay uniformly faster than any power, so the sum of the absolute derivatives in the high bands tends pointwise to zero. The physical stress and dissipation estimates in the companion note give \((DJ)^{3/4}\le C_{X(0)}D\). Dominated convergence proves the second estimate of (1).

At an increasing record \(t_j\) put \(X_j=U(t_j)^{1/3}\). The established finite-band estimate gives at least \(3X_j/256\) of first moment on either sign in \(X_j/128<|\omega|\le64X_j^2\), for all sufficiently large \(j\). Let \(\mathcal I_j\) contain all dyadic bands whose supports intersect this annulus. They have \(N\ge X_j/256\). Their total signed energy on each side exceeds \(3X_j/256\). Write \(B_j\) for the integral in (1) with \(W=X_j/256\). On a time interval of duration \(h\), the entire vector of signed dyadic energies with \(N\ge X_j/256\) differs from its value at \(t_j\) by at most \(h^{1/3}B_j^{2/3}\) in the sum of absolute differences. In particular, with \(h=(X_j/512)^3/B_j^2\), every fixed selection of bands inside \(\mathcal I_j\), on any choice of signs, changes in total by at most \(X_j/512\). The initial high-frequency band mass tends to zero by smoothness, so \(B_j>0\) and the full backward time interval lies in positive time for large \(j\). Both directions have duration divided by \(U(t_j)\) tending to infinity. This persistence still permits very slow transfer to higher normalized frequencies over the infinite lifetime. A bound on its accumulated mass is required for the general length question.

## Removing the component of the force due to similarities

There is a smaller right-hand side in (1). In the physical \(L^2(ds)\) space on each time slice define
\[
 D_{\rm shape}=\inf_{p\in\mathbb C,\ a,b\in\mathbb R}\int
   |F+(p+aX+biX)\cdot N|^2\,ds.
\]
The infimum is a minimum since this is a finite-dimensional linear subspace. It vanishes on every exact similarity flow. The actual bound is \(\sum_{N,\sigma}|\dot h_{N,\sigma}|\le C\sqrt{D_{\rm shape}J}\).

Indeed take a field \(V=p+aX+biX\) and let \(f=-V\cdot N,\ v=V\cdot T\). Since \(X_u=LT,\ T_u=KN,\ N_u=-KT\), one has \(v_u=aL-Kf\) and \(f_u=Kv-bL\). In the integration-by-parts formula insert \(f,v\) in place of the force and the tangential speed. Its left side reduces to \(bL\int N\cdot AT\,du\). The latter integral is zero because \(N=iT\) and Parseval gives \(\operatorname{Re}\sum_n\overline{ic_n}\,a(\omega_n)c_n=0\) for each real symbol \(a\). Consequently \(\int f[N\cdot(AT)_u+K C_A]\,du=0\). The genuine flow variation is therefore unchanged upon replacing \(F\) by \(F-f\) on the right. Minimizing its Cauchy–Schwarz bound gives the stated improvement simultaneously for all finite signed sums.

In particular the sufficient condition
\[
                 \int_0^\infty \sqrt{D_{\rm shape}(t)J(t)}\,dt<\infty
\]
implies convergence of the entire vector \((h_{N,\sigma})\) in the space of absolutely summable sequences. This gives bounded half-order tangent energy and hence the fourth-root length bound by the record theorem in the companion note. The projected normal force is zero also for rotating or off-center expanding profiles. The ordinary energy law only controls \(\int D\,dt\), so convergence of this projected action for every flow remains to be proved.

The phase remainder estimate and antisymmetry under interchanging the endpoints have been kernel checked in the length project's Lean module. The maximal multiplier estimate and the flow consequences above are analytic proofs.
