# A weak contact suffices for strict migration after a smooth perturbation

Let \(X(t,u)\) be a smooth closed immersed plane free elastic flow, \(T>0\), and \(e\) a fixed unit vector. Write \(Y(u)=e\cdot X(0,u)\), \(H=\max Y\), \(l=\min Y\), and
\[
 g=\min_u e\cdot X(T,u)-H.
\]
Suppose the parameter set \(\{Y=H\}\) has one-dimensional measure zero. This includes every regular trigonometric-polynomial initial immersion and every real analytic regular initial immersion. For each \(0<\eta<1\) there are an integer \(N\ge1\) and arbitrarily small positive \(\epsilon\) for which the genuine closed flow from the initial positions
\[
 X_\epsilon(0,u)=X(0,u)-\epsilon w(u)^N e,\qquad
 w=(Y-l)/(H-l)
\]
has upward gap at least \(g+(1-\eta)\epsilon\) at the **same physical time \(T\)**. The perturbation converges in all smooth norms. It preserves embeddedness of the initial immersion whenever that immersion is embedded.

Consequently, if the entire initial and final images are weakly separated by a line, with the specified measure-zero support on the initial side, then the unrestricted strict-migration existence question has an affirmative answer. A neighbouring initial curve realizes the strict separation. This implication does not require a unique terminal minimizer or any sign condition on the initial velocity. No weak contact with these hypotheses has yet been exhibited for a genuine closed free elastic flow. [Original migration question](https://arxiv.org/html/2404.12619v3#S1.SS2)

## Terminal smoothing on a fixed reference trajectory

Work on one compact material parameter circle with its fixed coordinate measure \(du\). There is a constant \(C_T\) and a smooth-data neighbourhood of the given initial immersion such that solutions from nearby initial positions have parametrizations satisfying
\[
 \sup_u |X_1(T,u)-X(T,u)|\le C_T\|X_1(0,\cdot)-X(0,\cdot)\|_{L^2(du)}. \tag{1}
\]
The parametrizations at time zero are precisely those used in the norm. The input must belong to the chosen strong neighbourhood. Its \(L^2\) norm alone does not specify that neighbourhood.

Here are details of the parabolic argument. Use the Cartesian velocity \(G(x)\) of [the material-coordinate formula](../MaterialSupportVelocity/SupportAndSlabs.md), whose leading term is \(-|x_u|^{-4}x_{uuuu}\) and whose remaining terms are smooth functions of its first three spatial derivatives on immersions. Given the reference evolution, prescribe the smooth scalar
\[
 b(t,u)=(X_t-G(X))\cdot X_u/|X_u|^2 .
\]
Use the same \(b\) for the nearby equation \(x_t=G(x)+bx_u\). Its normal speed is the geometric elastic speed. On a compact smooth time interval the tangential term can be removed by the smooth flow of a scalar periodic vector field.

For clarity, fix an integer \(m\ge 10\) and use the space \(C_tH^m\cap L^2_tH^{m+2}\) with time derivative in \(L^2_tH^{m-2}\). Near the smooth immersed reference, the map taking \(x\) to \((x(0),x_t-G(x)-bx_u)\) is continuously differentiable into \(H^m\times L^2_tH^{m-2}\). This follows from multiplication on periodic Sobolev spaces and the uniform positive lower bound on \(|x_u|\). Its linearization is the initial trace and a uniformly parabolic operator with smooth coefficients, scalar leading part \(\partial_t+a(t,u)\partial_u^4,\ a\ge a_0>0\), and matrix coefficients of order at most three. This linear map is an isomorphism on the whole compact interval. One proof uses Fourier Galerkin projection. Differentiate the linear equation through order \(m\), pair with the corresponding derivatives of the solution, and integrate by parts twice on the circle. The leading term controls \(\|v\|_{H^{m+2}}^2\) modulo \(\|v\|_{H^m}^2\). The first commutator with \(a\) has effective order three on \(\partial_u^m v\) and is integrated by parts once. Interpolation and Young's inequality absorb all remaining commutators. Integration by parts on the source bounds its pairing by \(C\|f\|_{H^{m-2}}\|v\|_{H^{m+2}}\). The Fourier projections commute with derivatives and disappear when paired with any Galerkin test function. Gronwall gives a uniform \(L^\infty_t H^m\) bound and an \(L^2_t H^{m+2}\) bound. The equation bounds \(v_t\) in \(L^2_t H^{m-2}\). Weak compactness gives the solution, the same estimate gives uniqueness, and the Hilbert triple \(H^{m+2}\subset H^m\subset H^{m-2}\) gives the strong time trace in \(H^m\). The inverse function theorem yields persistence and continuous dependence on the full reference interval. Smooth data yield smooth solutions by differentiating the uniformly parabolic equation and estimating successive derivatives. This is the energy argument for the scalar-principal system on the parameter circle. [Mantegazza–Martinazzi, quasilinear parabolic equations](https://arxiv.org/abs/1010.0733)

Now take the **actual finite difference** \(V=X_1-X\) of the nearby solutions in this gauge. Its exact equation has the form
\[
 V_t=-aV_{uuuu}+\sum_{j=0}^3 A_j(t,u)\partial_u^j V .
\]
For example, the difference of the two principal coefficients multiplies the fixed reference fourth derivative, and can be written as a matrix times \(V_u\). The segment joining the two first derivatives is bounded away from zero throughout a sufficiently small strong neighbourhood. Smoothness of the coefficient functions gives uniform spatial bounds for the coefficients and all derivatives needed below. These uniform bounds can be fixed before choosing the shape of a perturbation.

Two integrations by parts give, for some uniform positive \(c,C\),
\[
 \frac{d}{dt}\|V\|_2^2+c\|V_{uu}\|_2^2\le C\|V\|_2^2 .
\]
For the principal term expand \((aV)_{uu}\cdot V_{uu}\). The term of order three is integrated once and controlled by interpolation of \(V_u\) between \(V\) and \(V_{uu}\). The argument works for nonsymmetric matrices \(A_3\). Gronwall bounds both \(\sup\|V\|_2^2\) and \(\int_0^T\|V\|_{H^2}^2\,dt\) by a constant times \(\|V(0)\|_2^2\). At some \(s\in[T/4,T/2]\), \(\|V(s)\|_{H^1}^2\le C_T'\|V(0)\|_2^2\). Differentiate once in \(u\), estimate the pair \((V,V_u)\) by the same energy argument and propagate its \(L^2\) bound from \(s\) to \(T\). The new leading commutator \(a_u V_{uuuu}\) is of order three in \(V_u\). The one-dimensional embedding \(H^1\hookrightarrow C^0\) gives (1). The constant depends on the smooth reference and \(T\), but is uniform in the small strong neighbourhood.

## Lowering the initial supporting height

A closed regular planar immersion cannot be contained in a line: its scalar coordinate along the line would have a critical point. Hence \(H-l>0\). We have \(0\le w\le1\) and \(w<1\) almost everywhere. By dominated convergence \(\|w^N\|_2\to0\). Choose \(N\ge1\) such that \(C_T\|w^N\|_2<\eta\). Fix this \(N\) and take \(\epsilon>0\) small enough for the strong neighbourhood above, with \(\epsilon N<H-l\). The scalar map \(y\mapsto y-\epsilon ((y-l)/(H-l))^N\) is strictly increasing on \([l,H]\). It takes \(H\) exactly to \(H-\epsilon\). Acting on the plane it preserves the transverse coordinate and is a diffeomorphism on a neighbourhood of the height strip onto its image. Immersion, all intersections and initial embeddedness are therefore preserved. Applying (1), every terminal height drops by at most \(\eta\epsilon\), so the claimed gap improvement follows.

For the concrete [candidate with two unique vertical supports](../MaterialSupportVelocity/SupportAndSlabs.md) the argument applies at each fixed positive time. The exponent, neighbourhood size and gain sufficient to overcome its observed finite negative gap are not bounded by the existence argument. The direction can nevertheless be used in forward computations without integrating a fourth-order equation backwards.

## Compact finite Fourier families

Fix a degree bound, an upper bound on the absolute values of all real Fourier coefficients (including the constant), a strictly positive lower bound on material speed, and a closed time interval \([T_0,T_1]\subset(0,\infty)\). The set of admissible plane-valued trigonometric polynomials is compact in every smooth norm. Speed is a continuous function of the coefficients uniformly in the material parameter. Unit projection directions form a compact circle. For these parameters the two-time directional gap is continuous, by persistence near each trajectory and compactness of the parameter circle. Each initial projection is a nonconstant trigonometric polynomial, so it has finitely many maximizers.

Suppose there is a sequence in this **one fixed family**, with gaps tending to zero, allowing variation of the direction and observation time. A convergent subsequence then attains zero gap on a smooth regular limit. The preceding perturbation proves the existence of a strictly migrating smooth closed flow. One can also approximate that perturbed initial curve in \(C^m\) by trigonometric polynomials with rational real coefficients, retaining immersion and the strict gap. One may choose a rational positive observation time and a unit direction with rational coordinates, by continuity and density. Conversely any strictly migrating smooth flow gives such a rational polynomial example by restarting at its first slice and using the same approximation argument. Thus if unrestricted strict migration never occurs, the entire specified compact Fourier family has a uniform strictly negative gap. Bounds that change along the sequence, or negative floating-point gaps at finitely many candidates, do not establish the limiting premise.

## Formal scope

There is also an intrinsic positive-time estimate with a constant depending only on the initial bending-energy ceiling along a connecting family. It gives a residual criterion for comparing a specified smooth approximate history to the genuine terminal image. [Intrinsic stability](IntrinsicStability.md) · [Normal energy identity](NormalStability.md) · [Normal residual criterion](ForcedPath.md)

Lean proves the localized mass convergence under an arbitrary finite measure, the bound over every initial label after the height change, and strict separation of the full images from weak contact and the stated terminal smoothing estimate. The actual geometric-flow estimate (1), its persistence in the material gauge, and the finite-family compactness argument are written proofs. The concrete highest-point and lowest-point certificates are in the separate material-support note. [HeightCapPerturbation.lean](../../Migration/HeightCapPerturbation.lean)

