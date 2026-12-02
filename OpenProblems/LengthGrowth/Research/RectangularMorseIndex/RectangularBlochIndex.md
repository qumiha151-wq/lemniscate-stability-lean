# Index and long-wave spectrum of Euler's rectangular elastica

On $n$ arclength periods of the rectangular elastica, the periodic Jacobi operator for normal variations has exactly $2n-1$ negative eigenvalues and two zero eigenvalues, counting multiplicity. The two translation eigenvalues of the *flow* linearization split with opposite signs at small nonzero wave number. Compactly supported variations of actual closed initial curves can realize both signs. These spectral counts, their asymptotics and the localization are written proofs. Lean checks the Jacobi equations, the clamped determinant and the inflection jets used below. The application to the length growth of one closed flow is given separately. [Jacobi field calculations](../../LengthGrowth/ActualFlow/RectangularJacobiFields.lean) · [Morse index and length growth](MorseIndexAndLength.md)

## Frame, operator and four independent Jacobi fields

Choose the nonconstant periodic solution $k$ of $k''=-k^3/2$ with $k(0)=0$, $k'(0)=h>0$. Write $P$ for the least period. The first integral is $k'^2+k^4/4=h^2$. Reflection and separation give simple zeros precisely at $jP/2$. With counterclockwise quarter turn $\mathsf R$, use the physical frame
$$
 T=(k^2/(2h),-k'/h),\qquad N=\mathsf RT=(k'/h,k^2/(2h)),\qquad X'=T,\quad X(0)=0.
$$
The first integral gives $|T|=1$ and $T'=kN$. The axial coordinate $X_1(s)=\int_0^s k^2/(2h)$ strictly increases, and $X_2=-k/h$. The immersion is translation-periodic, with $X(s+P)=X(s)+(d,0)$ for $d=X_1(P)>0$.

Linearizing $F=k''+k^3/2$ at the stationary wave in a normal field $vN$ gives
$$
 Jv=v''''+(p v')'+qv,\qquad p=5k^2/2,\quad q=3(k')^2-k^4/2.
$$
Indeed $\delta k=v''+k^2v$ and $\delta\partial_s=kv\partial_s$. The normal flow uses $-J$ and the energy Hessian uses $J$. The real symmetric form is $\mathcal Q(v,w)=\int(v''w''-pv'w'+qvw)\,ds$, with complex conjugation on the first factor for complex fields. Related half-period free-boundary instability results use different boundary conditions. [Normal variation at a rectangular wave](../SaturationGeometry/FiniteOrderRecordGrowth.md) · [Deckelnick, Grunau, Nürnberg, Wheeler and Wheeler, Appendix B](https://arxiv.org/abs/2512.19015)

Translation, scaling and rotation preserve stationarity. Their four normal components are
$$
 u_1=N_1,\quad u_2=N_2,\qquad v_1=X\cdot N,\quad v_2=(\mathsf RX)\cdot N=X\cdot T .
$$
Tangential variation contributes a multiple of the spatial derivative of the identically zero force. Alternatively the pairs $(a,b)=(u_1,u_2),(v_1,v_2)$ satisfy $a'=A-kb,\ b'=B+ka$ with $(A,B)=(0,0),(0,1)$ respectively. Differentiation and $k''=-k^3/2$ give $Ja=Jb=0$, also for the second component by applying the first-component calculation to $(b,-a)$. The vectors of derivatives of orders zero through three at $0$ are respectively
$$
 (1,0,0,0),\quad(0,0,h,0),\quad(0,0,0,-2h),\quad(0,1,0,0).
$$
These span the initial data of the fourth-order equation. Both $u_i$ are periodic. The other fields obey $v_i(s+P)=v_i(s)+d u_i(s)$. These relations also hold after spatial differentiation. They completely determine the monodromy at spectral value zero.

## Clamped crossings and the periodic form

On $[0,\ell]$ first impose $f=f'=0$ at both ends. The self-adjoint realization with domain $H^4\cap H^2_0$ is bounded below and has compact resolvent by the closed elliptic form on $H^2_0$. The Jacobi fields satisfying the left endpoint conditions are spanned by $u_2$ and $v_1$. Since $u_2'=ku_1$, $v_1'=-k X\cdot T$, and $T=(u_2,-u_1)$, their right endpoint determinant equals
$$
 u_2v_1'-u_2'v_1=-kX_1.
$$
As $X_1(\ell)>0$, a zero eigenvalue occurs exactly when $\ell=jP/2$, $j\ge1$. At that point $u_2=u_2'=0$, and $v_1=X_1u_1\ne0$. The nullspace is therefore the single line spanned by $u_2$.

For small positive $\ell$ the form is positive definite. Indeed $\|f'\|_2\le\ell\|f''\|_2$ and $\|f\|_2\le\ell^2\|f''\|_2$. To count crossings, rescale $s=\ell x$ onto $[0,1]$. The clamped operator then has fixed $H^4\cap H^2_0$ domain and analytic coefficients in $\ell>0$, since the oscillator is real analytic. Each simple zero eigenvalue has a differentiable eigenfunction and eigenvalue branch in this parameter. The branch is differentiable in the graph norm, equivalent locally to the $H^4$ norm by ellipticity. Only finitely many eigenvalues can affect the index on a compact range of $\ell>0$, by the uniform principal term and bounded lower terms in the rescaled form. [Analytic perturbation of self-adjoint operators, theorem (A)](https://www.mat.univie.ac.at/~michor/perturb.pdf)

At a crossing let $y=u_2$ and let $z=\partial_\ell y_\ell$ in the original spatial variable. The analytic initial jets and the eigenvalue equation extend the branch locally in space beyond its moving right endpoint. Differentiating there gives $z(\ell)=0$, $z'(\ell)=-y''(\ell)$ and $z(0)=z'(0)=0$. The Green form
$$
 \mathcal B(f,g)=fg'''-f'g''+f''g'-f'''g+p(fg'-f'g)
$$
has derivative $fJg-gJf$. As $Jz=\lambda' y$ at the crossing,
$$
 \lambda'\int_0^\ell y^2=\mathcal B(y,z)(\ell)-\mathcal B(y,z)(0)
                         =-|y''(\ell)|^2=-h^2.
$$
Each crossing enters the negative spectrum as $\ell$ increases. Hence the index for the clamped form on $[0,nP]$ is $2n-1$ from the *interior* crossings; the endpoint crossing itself is a zero eigenvalue.

The periodic $H^2$ form domain requires matching values and first derivatives. The rotation field $v_2$ meets precisely these two matching conditions, since $v_2(s+nP)-v_2(s)=nd\,u_2(s)$ and $u_2(0)=u_2'(0)=0$. Every periodic $H^2$ function decomposes uniquely into a clamped function plus a linear combination of $u_1$ and $v_2$. Their initial value/slope pairs are $(1,0)$ and $(0,1)$. Both are form-orthogonal to all clamped functions by two integrations by parts and their Jacobi equations. The periodic operator-null field $u_1$ is form-orthogonal to the whole periodic domain. Finally
$$
 \mathcal Q(v_2,v_2)=[\,v_2''v_2'-(v_2'''+pv_2')v_2\,]_0^{nP}=ndh>0 .
$$
Indeed $v_2=0,v_2'=1$ at both ends and $v_2''(nP)-v_2''(0)=nd\,u_2''(0)=ndh$. Thus the index stays $2n-1$. The periodic operator kernel is exactly $\operatorname{span}(u_1,u_2)$ by monodromy.

## Bloch splitting at zero wave number

Let $\xi$ be physical wave number and impose endpoint multiplier $e^{i\xi P}$ on all four jets. Conjugation by $e^{i\xi s}$ gives an analytic family on a fixed periodic $H^4$ domain. It is self-adjoint with compact resolvent. Near zero its two real eigenvalue branches and an orthonormal choice of eigenvectors are real analytic by the theorem cited above. Write $y_\xi$ for the eigenvector restored to quasi-periodic boundary conditions. Let $y_0=\sum c_j u_j$. For the real fields $u_i$ Green's formula gives
$$
 \lambda(\xi)\int_0^P u_i y_\xi=(e^{i\xi P}-1)\mathcal B(u_i,y_\xi)(0).
$$
The initial jets give $\mathcal B(u_i,u_j)=0$. Differentiating the identity yields $\lambda'(0)=0$ since $y_0\ne0$ and the Gram matrix is positive definite. Thus $J\,\partial_\xi y_\xi|_0=0$, while its period increment is $iP y_0$. The four-field monodromy gives
$$
 \partial_\xi y_\xi|_0=\frac{iP}{d}\sum_j c_j v_j+\text{a periodic Jacobi field}.
$$
Directly at $0$, where $p(0)=0$, the matrix $(\mathcal B(u_i,v_j))$ is $\operatorname{diag}(-2h,h)$. The Gram matrix of $(u_1,u_2)$ equals $\operatorname{diag}(2P/3,P/3)$. Its cross term integrates a constant times $(k^3)'$. The diagonal values follow by integrating $(kk')'=(k')^2-k^4/2$ and the first integral. Comparing the second-order coefficients in Green's formula gives generalized eigenvalues $+3hP/d$ along $u_1$ and $-3hP/d$ along $u_2$ for $J$. The coefficients are distinct. Complex conjugation exchanges $\xi$ and $-\xi$ and preserves each sign branch, so the analytic eigenvalues are even. The flow growth rates are consequently
$$
 \mu_{\parallel}(\xi)=-(3hP/d)\xi^2+O(\xi^4),\qquad
 \mu_{\perp}(\xi)=+(3hP/d)\xi^2+O(\xi^4).
$$
The longitudinal translation modulation decays to linear order in time evolution, while the transverse one grows. At any nontrivial unit-modulus period multiplier the zero-energy monodromy has no eigenvector with that multiplier. Therefore the number of negative eigenvalues of the one-period Bloch Jacobi operator is constant for $0<\xi<2\pi/P$. The small-$\xi$ splitting and one negative periodic eigenvalue show that the number there is exactly two.

## What exact closure permits

There is a sequence of genuine closed initial curves containing arbitrarily long arcs exactly equal to the rectangular carrier. One construction on a long half of the curve sets $k=a(s)k_0(\int_0^s a)$ for a rectangular oscillator $k_0$ and a smooth compactly supported nonnegative $a$ equal to one on the desired plateau. Choosing the total phase to be an odd multiple of the positive half-period makes the integrated curvature $\pi$. Repeating the half makes the tangent reverse and yields exact closure after the second half. The positive half-wave turning is $\pi$ by the first integral. [Closed construction and force estimates](../WaveFormation/WaveFormationDissipation.md)

Take a smooth cutoff $\chi(s/B)$ supported within the stationary plateau. For either small-$\xi$ Bloch eigenfunction normalized on a cell, the relative residual satisfies
$$
 \frac{\|(J-\lambda(\xi))(\chi(s/B)y_\xi)\|_2}{\|\chi(s/B)y_\xi\|_2}
 \le C/B .
$$
Indeed the commutator differentiates the cutoff at least once, the first three derivatives of $y_\xi$ are uniformly bounded by analytic dependence on the compact cell, and the squared norm of the cutoff field is bounded below by $cB$ using a subinterval where $|\chi|$ is bounded away from zero. Choose $B\xi^2\to\infty$ and then the required plateau size. At least one real or imaginary part has the same residual bound up to a fixed factor. On its support $F=0$ and the actual second variation is the Jacobi form. The two signs thus occur for actual closed smooth initial data in the normal graph Hessian. The full periodic count above concerns the translation-periodic carrier. The nonstationary closed flow evolves away from its initial configuration and this construction supplies no control of its nonlinear evolution over all time.
