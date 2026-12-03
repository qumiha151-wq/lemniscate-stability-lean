# Increase of the full normal graph index on a smooth free elastic flow

The negative index of the affine normal graph Hessian of bending energy can increase along a single physical free elastic flow. The examples here have positive curvature, are primitive as parametrized immersions, and have high turning number. Their length–energy product is strictly decreasing during the increase in index. A monotonicity result specific to *increasing* product records would therefore require a further argument.

**Theorem.** Let \(m,j\) be positive solutions of \(m^2-2j^2=-1\) with \(m\) sufficiently large. There is a smooth closed free elastic flow of turning number \(m\), primitive throughout the time interval below, for which the full real normal graph index at the initial time is \(I_m-1\) and at a later positive time is \(I_m\), where
\[
 I_m=2\,\#\{n\in\mathbb N:m/\sqrt2<n<\sqrt2m\}.
\]
On the intervening interval \(U=EL\) decreases strictly, with \(U(0)-U(t_1)=O(m^{-2})\). All estimates include every smooth real periodic normal variation on the full immersed curve.

## A closed initial immersion and its actual evolution

Put \(M=2\pi m\), \(r=j/m\), \(a=6/m^2\), and prescribe on the arclength circle of length \(M\)
\[
 k(u,0)=1+a\cos(2ru).
\]
The Pell equation has infinitely many such solutions, given by \(m+j\sqrt2=(1+\sqrt2)^{2h+1}\); \(m\) is odd and \(\gcd(m,2j)=1\). The curvature is positive and its integral is \(M\). On each of the \(2j\) intervals of length \(l=\pi/r\) the tangent turns by \(l=2\pi m/(2j)\). Integration of the unit tangent constructs a smooth regular closed curve since its successive displacements differ by rotation through \(l\) and these rotations sum to zero. The least period of the scalar curvature is \(l\); a shorter traversal of the immersion would require a curvature period \(h l\) at which the tangent also repeats, hence \(2j\mid h\). This proves primitivity of the initial curve. We use the global smooth flow starting from this curve. [Free flow, global existence and scaling](https://arxiv.org/html/2404.12619v3)

Choose the arclength-proportional gauge \(ds=R\,du\), \(R=L/M\), and time \(d\tau=R^{-4}dt\). Let \(\kappa=Rk\), \(f=\kappa_{uu}+\kappa^3/2\), and let angle brackets denote the mean over \(M\). In the gauge with zero mean tangential speed the actual flow satisfies
\[
 \kappa_\tau=b\kappa-f_{uu}-\kappa^2 f+v\kappa_u,\qquad
 b=\langle\kappa f\rangle,\qquad
 v_u=b-\kappa f,\qquad \langle v\rangle=0,\qquad R_\tau=bR . \tag{1}
\]
Indeed the physical normal velocity is \(-F=-R^{-3}f\) and the physical tangential velocity is \(R^{-3}v\). The variations of arclength and curvature give (1) by differentiation. Its spatial mean is constant, \(\langle\kappa\rangle=1\). Uniqueness and translation invariance preserve the initial \(l\)-periodicity, so all coefficients can be computed on one cell. Conversely a smooth small solution of (1) over the finite interval considered below gives the same physical solution by uniqueness; \(R_\tau=bR\) and \(dt=R^4d\tau\) keep physical time finite and positive there.

Here and below constants in the error bounds are independent of large \(m\). Write \(x=2ru\), a coordinate of period \(2\pi\) on one cell. At \(\kappa=1\), the linear equation on mean-zero \(h=\kappa-1\) is
\[
 h_\tau=A_r h,\qquad A_r=-(2r)^4\partial_x^4-\tfrac52(2r)^2\partial_x^2-2 .
\]
Indeed \(b=1/2\) at that point, its first variation on mean-zero fields vanishes, and \(v\kappa_u\) has no linear term. Put \(\gamma_r=(2r)^4-\tfrac52(2r)^2+2=1+O(m^{-2})\). For \(0\le\tau\le T=\log 4\), the actual solutions obey
\[
 h(x,\tau)=a e^{-\gamma_r\tau}\cos x+z(x,\tau),\qquad
 \|z\|_{H^6(\mathbb T)}+\|z_\tau\|_{H^2(\mathbb T)}\le C a^2 .
 \tag{2}
\]
For completeness, the nonlinear remainder in (1) has zero value and derivative at zero and is locally smooth from \(H^6\) to \(H^4\). Expanding \(f_{uu}\) leaves only two spatial derivatives in this remainder. The periodic primitive defining \(v\) is bounded on mean-zero data, and the one-dimensional Sobolev product bound controls all products. These estimates are uniform for \(r\) in a fixed small neighborhood of \(1/\sqrt2\). The Fourier multiplier for \(e^{tA_r}\) gives a uniform \(H^4\to H^6\) bound \(C_T(1+t^{-1/2})\) on \(0<t\le T\) and a uniform \(H^6\to H^6\) bound there. The Duhamel equation, using the integrable kernel, is a contraction in a ball of radius \(C a\) in \(C([0,T];H^6)\) for small \(a\). Subtracting its linear solution gives the \(H^6\) part of (2), and using (1) in \(H^2\) gives the time-derivative bound. Smoothness follows from the smooth initial curve and the free-flow equation.

The first Fourier coefficient of \(h\) in the variable \(x\) stays nonzero by (2), so every curvature period in \(u\) is an integer multiple of \(l\). Its mean on each such cell remains one. The tangent rotates by \(l\) across one cell in the normalized arclength coordinate, and the primitivity argument continues to hold throughout the interval. Also \(\kappa>0\) there. Since
\[
 U=(M^2/2)\langle\kappa^2\rangle,\qquad
 U_\tau=M^2\langle h h_\tau\rangle
       =-\tfrac12 M^2\gamma_r a^2e^{-2\gamma_r\tau}+O(M^2a^3),
\]
the record sign is strictly negative throughout and the total drop is \(O(m^{-2})\).

## Counting every negative mode on the full period

Uniform spatial dilation preserves the sign and index of the normal graph form. On the rescaled length-\(M\) curve it is
\[
 Q_\kappa(w)=\int_0^M\big[(w'')^2+3\kappa^2ww''+\kappa^4w^2+
                  \tfrac12\kappa^2(w')^2\big]\,du .
\]
The natural form domain is periodic \(H^2\); finite-dimensional strictly negative spaces therein can be approximated by smooth ones, so both definitions of the index agree. Let \(B=(1+\partial_u^4)^{-1/2}\). It is an isomorphism from real periodic \(L^2\) onto periodic \(H^2\). Represent \(Q_\kappa(B\cdot)\) by its bounded self-adjoint \(L^2\) operator. At \(\kappa=1\) its eigenvalue at frequency \(\xi=n/m\) equals
\[
 \sigma(\xi)=\frac{P(\xi^2)}{1+\xi^4},\qquad P(y)=(y-\tfrac12)(y-2).
\]
This yields \(I_m\) for the circle, counting cosines and sines. The Hessian formula follows by integrating a full derivative in the physical graph density. [Affine normal graph Hessian](../RectangularMorseIndex/MorseIndexAndLength.md)

Put \(A(\tau)=a e^{-\gamma_r\tau}\). The first-order perturbation of the *unconjugated form* is \(A(\tau)\) times
\[
   H_r(w)=\int_0^M\cos(2ru)
       \big[6ww''+4w^2+(w')^2\big]\,du .
\]
After conjugation by \(B\), the error is bounded by \(C a^2\) in operator norm, uniformly in \(m\). This follows from (2) in the supremum norm and the \(L^2\) bounds of \(B,\partial_u B,\partial_u^2B\), all at most one. It covers arbitrary periodic \(w\), including functions that have no symmetry under a cell shift.

Use the real four-dimensional space \(V\) of cosine and sine at frequencies \(r\) and \(2r\), and its full orthogonal complement in length-\(M\) periodic \(L^2\). The only zeros of \(\sigma\) are \(\pm1/\sqrt2,\pm\sqrt2\), all simple. The nearest lattice frequencies are \(\pm r,\pm2r\), within \(C/m^2\). Every other frequency stays at least \(1/m-C/m^2\) from these zeros. Since \(\sigma(\xi)\to1\) at infinity, the unperturbed compressed operator on \(V^\perp\) has distance at least \(c/m\) from zero. The perturbation on this complement is \(O(a)=O(m^{-2})\), so its negative count stays the same by the straight-line homotopy, and its inverse is bounded by \(C m\). The off-diagonal block between \(V\) and \(V^\perp\) has norm \(O(a)\). Completing the square on the complement, the full index is its negative count plus that of a real four-dimensional Schur complement on \(V\). The latter differs from the unperturbed four-mode diagonal plus the compression of \(A(\tau)H_r(B\cdot)\) by at most \(C(a^2+ma^2)=O(m^{-3})\). This argument counts all shifts and Fourier sectors at once.

On the inner pair \(\cos(ru),\sin(ru)\), the first-order unconjugated shifts divided by the squared norm are respectively \(+(4-7r^2)/2\) and \(-(4-7r^2)/2\). To see this, use \(w''=-r^2w\), \((w')^2=r^2(1-w^2)\) and \(\langle\cos(2ru)\cos^2(ru)\rangle=1/4\); for the sine this last average is \(-1/4\). The mixed term vanishes by reflection. On the outer pair the entire first-order compression vanishes: products there have frequencies zero or \(4r\). Products of an inner and an outer mode have frequencies \(r,3r\), giving zero off-diagonal compression. Conjugation divides the inner diagonal by \(1+r^4\) and the outer diagonal by \(1+(2r)^4\).

Finally \(r^2=\tfrac12+\tfrac1{2m^2}\). Thus
\[
 P(r^2)=-\tfrac3{4m^2}+O(m^{-4}),\qquad
 P(4r^2)=\tfrac3{m^2}+O(m^{-4}),\qquad
 (4-7r^2)/2=\tfrac14+O(m^{-2}).
\]
At \(\tau=0\), \(A=6/m^2\), so the inner diagonal has one positive and one negative entry. At \(T=\log4\), \(A=(3/2)m^{-2}+O(m^{-4})\), making both inner entries negative. Both outer entries stay positive at both times. Each asserted endpoint sign has a margin \(c/m^2\) after the denominators from \(B\) are included, which dominates the full Schur error \(C/m^3\). For the unperturbed circle the two inner entries are negative and the two outer entries positive. The complete endpoint counts are consequently \(I_m-1\) and \(I_m\), as claimed.

This is a written perturbative proof. Lean verifies the endpoint diagonal margins before the spectral remainder is added. Its comparison concerns two slices of the same solution and the total index; the individual examples have different turning numbers as \(m\) varies. The result rules out nonincrease of the full index throughout every trajectory. Whether a single trajectory can create arbitrarily many new negative directions at increasing length–energy records remains unresolved. [Four-mode arithmetic](../../LengthGrowth/ActualFlow/FourierTranslationTrace.lean) · [Persistent negative spaces during strict records](ForceOnNegativeDirections.md)
