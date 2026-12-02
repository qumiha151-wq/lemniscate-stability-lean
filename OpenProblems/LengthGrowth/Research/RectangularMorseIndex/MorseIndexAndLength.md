# Length growth and the normal graph Morse index on one closed elastic flow

For one smooth global closed planar free elastic flow, the fourth-root length bound holds if and only if the index of the bending energy in affine normal graph coordinates remains bounded along its trajectory. It suffices to bound the index only at increasing records of the length–energy product. A slice with $(EL)'\ge0$ and large $EL$ has at least $c(EL)^{1/3}$ independent negative directions. These implications have written proofs below. Lean verifies the localized translation trace, its relation to the physical length derivative, and a coercive bound on the normal graph Hessian. Whether every trajectory satisfies these equivalent bounds remains open. [Translation trace](../../LengthGrowth/ActualFlow/TranslationLengthHessian.lean) · [Coercive bound](../../LengthGrowth/ActualFlow/GraphHessianCoercivity.lean) · [Miura and Wheeler, §1.2](https://arxiv.org/html/2404.12619v3#S1.SS2)

## The second variation in a fixed chart

Let $X_t=-FN$, $F=k_{ss}+k^3/2$, with $s$ arclength and $N$ the counterclockwise normal. Write $L$ for length, $E=\tfrac12\int k^2\,ds$ for bending energy, $D=\int F^2\,ds$ for dissipation, and $U=EL$. Then $E'=-D$ and $L'=\int kF\,ds$. The regular closed curve has $E,D>0$ by the dilation first variation. All spatial integrals are over one period unless a subset is specified. At each slice define
$$
 \mathcal H(v)=\left.\frac{d^2}{d\epsilon^2}\right|_0 E[X+\epsilon vN].
$$
Its index $I$ is the maximal real dimension of a subspace of smooth periodic scalar fields on which this form is negative definite. At a nonstationary slice this definition specifies the coordinate chart. A fixed spatial dilation preserves the index because transported normal graph variations scale the energy by a common positive factor.

Differentiating the graph density gives
$$
 \mathcal H(v)=\int\big[(v'')^2+4k^2vv''+k^4v^2+2kk'vv'+\tfrac32 k^2(v')^2\big]\,ds.
$$
Compactness and smooth regularity justify differentiating under the integral for all sufficiently small amplitudes. If $N_i$ are the two coordinate components of $N$ and $w$ is a smooth periodic real cutoff, the Frenet equations give the exact localized trace
$$
 \sum_{i=1}^2\mathcal H(wN_i)
 =-\int w^2 kF\,ds+\int \big[(w'')^2+\tfrac72 k^2(w')^2\big]\,ds. \tag{1}
$$
The difference of the two integrands is $(w^2kk'+2k^2ww')'$. For $w=1$ the trace equals $-L'(t)$ on the actual flow. These fields are the normal projections of ambient translations. The graph paths omit their tangential components. Integrating the derivative $(k^2vv')'$ in the density gives
$$
 \mathcal H(v)=\int\big[(v'')^2+3k^2vv''+k^4v^2+\tfrac12 k^2(v')^2\big]\,ds
 \ \ge\ \int \big[\tfrac12(v'')^2-\tfrac72 k^4v^2\big]\,ds. \tag{2}
$$
The remaining integrand is $\tfrac12(v''+3k^2v)^2+\tfrac12 k^2(v')^2$. [Normal graph density](../../LengthGrowth/ActualFlow/NormalGraphHessian.lean)

## Index lower bound at increasing records

**Theorem.** There are universal $P_0,c>0$ with the following property. In each of the following formulas dilate the given slice by the single fixed factor $m=(2E/L)^{1/2}$, using the physical $E,L$ before dilation. The resulting period is $P=\sqrt{2EL}$ and the average of the squared curvature is one. Let $M$ denote its maximum absolute curvature and put $d=D_{\rm phys}L^2/(8E^3)$. If $P\ge P_0$ and the physical $U'\ge0$, then
$$
 I\ge c\,P/M\ \ge c'\,P^{2/3}d^{-1/6}\ \ge c''(EL)^{1/3}. \tag{3}
$$
The first two lower bounds also hold without a sign condition on $U'$ if $d$ is smaller than a universal positive constant.

Use normalized spatial units throughout the proof. Thus $\int k^2=P$, $E=P/2$ and $D=Pd$. The time derivative at this instant may be evaluated on the solution with the same fixed dilation and time factor $m^4$. The sign of $U'$ is preserved. The identity $U'=EL'-LD$ and Cauchy–Schwarz then imply
$$
 2dP\le L'=\int kF\le P\sqrt d,\qquad 0<d\le1/4. \tag{4}
$$

Define the local quantity $A=(k_s^2+k^4/4)^{1/4}$. With stress $\mathbf S=(k^2/2)T+k_sN$, one has $|\mathbf S|=A^2$, $\mathbf S_s=FN$ and $k^2\le2A^2$. Fix $B$ sufficiently large and $\epsilon>0$ sufficiently small as specified below. At each point $x$ with $A(x)\ge a>0$, let $I_x$ be the interval centered at $x$ of radius $B/A(x)$. Assume $P>20B/a$. Call $x$ good if $\int_{5I_x}F^2\le\epsilon A(x)^5$.

At a good center, write $\sigma=A(x)(s-x)$ and $z(\sigma)=k(s)/A(x)$. Its initial data satisfy $z'(0)^2+z(0)^4/4=1$. On $|\sigma|\le5B$ the rescaled equation is $z''+z^3/2=f$ with $\|f\|_2\le\sqrt\epsilon$. Integration of the stress derivative gives $|A(s)^2/A(x)^2-1|\le\sqrt{10B\epsilon}$ there. In particular $z,z'$ are uniformly bounded. Comparison with the unforced oscillator with the same initial data by the integral equation and Gronwall's inequality gives a $C^1$ error bounded by $C_B\sqrt\epsilon$. All initial data on the compact oval $z'^2+z^4/4=1$ are phase translates of the same periodic rectangular oscillator.

The clamped normal Hessian on a complete rectangular period beginning at an increasing zero has strictly negative index at least one. Smooth compactly supported tests are dense in the clamped form domain, so one such test has Rayleigh quotient at most $-2\eta<0$. Choose $B$ larger than twice the rectangular period. For every choice of initial phase, a translate of this test then fits in $(-B,B)$. By the displayed density for $\mathcal H$ the quotient depends continuously on the curvature and its first derivative, uniformly over these translations. Choose $\epsilon$ small enough that its quotient for $z$ is at most $-\eta$ and that $z$ reaches absolute value bounded below by a universal positive constant in this window. Returning to the $s$ variable gives a test supported in $I_x$ with quotient at most $-\eta A(x)^4$. It also gives $A(x)\le C M$ and $\int_{5I_x}k^2\le C B A(x)$. [Clamped index and the first crossing](RectangularBlochIndex.md)

Write $\mathcal B_a$ for the centers with $A\ge a$ that fail the force test. At such a center $k(x)^2\le 2a^{-3}A(x)^5\le2a^{-3}\epsilon^{-1}\int_{5I_x}F^2$. Each $5I_x$ lies inside the interval of radius $5B/a$ around $x$. Fubini gives
$$
 \int_{\mathcal B_a} k^2\,ds\le\frac{20B}{\epsilon a^4}\,D. \tag{5}
$$
If the good centers carry squared-curvature mass at least $\delta P$ for some fixed $\delta>0$, select disjoint $I_{x_i}$ whose fivefold intervals cover those centers. For completeness, successively choose a radius at least half the supremum among unremoved intervals and discard all intersecting intervals. Each discarded interval is contained in the fivefold chosen one. The positive minimum possible radius on this particular compact slice guarantees finite termination. Then $\delta P\le C B\sum_i A(x_i)$ and $A(x_i)\le CM$, so at least $c_\delta P/M$ tests exist. Disjoint supports make their span negative definite.

For small $d$, take $a=1/2$. The mass where $A<a$ is at most $P/2$. Fix $d_0>0$ sufficiently small that (5) contributes at most $P/4$ for $d\le d_0$. The good mass argument applies, independently of $U'$. Enlarge $P_0$ to satisfy the interval size requirements.

For $d_0\le d\le1/4$ with $U'\ge0$, use a periodic smooth family $\{\phi_j\}$ with $\sum\phi_j^2=1$ on a mesh with spacing between $B_0$ and $2B_0$. Construct it from translates of one rescaled compact bump positive over a full mesh cell around its center, then divide by the square root of the sum of the squared bumps. For $P$ sufficiently large relative to the fixed $B_0$, each support lies in a circular interval of length at most $C B_0$. The pointwise sums of the squared first and second derivatives are bounded by $C B_0^{-2}$ and $C B_0^{-4}$ respectively. The support intervals admit a coloring with a bounded number of colors and disjoint intervals of each color, by their bounded number of neighbors on this regular mesh.

Take $B_0$ large enough that (1) and (4) give
$$
 \sum_{j,i}\mathcal H(\phi_jN_i)
 \le-2d_0P+C(B_0^{-2}+B_0^{-4})P\le-d_0P.
$$
Let $J$ be the set where the two-term trace for a single cutoff is negative and let $V$ be the union of the corresponding supports. Dropping the nonnegative cutoff costs in (1), using $\sum_{j\in J}\phi_j^2\le1$, and applying Cauchy–Schwarz give
$$
 d_0P\le\sum_{j\in J}-\sum_i\mathcal H(\phi_jN_i)
 \le \int_V|kF|\le\left(\int_V k^2\right)^{1/2}(dP)^{1/2}.
$$
In particular $\int_Vk^2\ge\mu P$ with $\mu=4d_0^2$. Fix $a\ge1$ so large that (5) is at most $\mu P/4$ at $d\le1/4$. If $\int_{\{A\ge a\}}k^2\ge\mu P/2$, the good centers carry at least $\mu P/4$, as required. In the remaining case $\int_{V\cap\{A<a\}}k^2\ge\mu P/2$. There $k^2\le2a^2$, hence $|V|\ge cP$. At least $c'P$ cutoffs have negative trace. Selecting a largest color yields at least $c''P$ disjoint supports, each with a negative test among its two component fields. Since $M\ge1$, this proves the first bound in (3). Finally the closed-curve stress bound $M^6\le2^{24}ED=2^{23}P^2d$ proves the remaining inequalities. [Stress and dissipation estimates](../ForcePersistence/ForceDissipationPersistence.md)

**The record sign matters.** One can choose actual smooth closed initial curves with unbounded $EL$ and bounded index. Join two straight segments of equal length by two fixed smooth caps. Construct the first half by a long straight segment followed by a unit-speed cap with compactly supported curvature in its interior and total turning $\pi$. For the second half use the half-turn of the first half and translate it to the first endpoint. The tangents then match and the displacements cancel. Only the caps contribute to $E,D$ and $L'$, which are fixed while $L$ tends to infinity. In particular $U'=EL'-LD<0$ for sufficiently long segments. Impose $v=v'=0$ at all four junctions, at cost of at most eight in codimension. On this subspace the straight segments contribute $\int(v'')^2\ge0$ and the two fixed clamped cap forms have finite index by (2) with the same integration by parts and the clamped boundary conditions. Compactness of the one-dimensional $H^2_0$ embedding into $L^2$ gives finiteness on each cap. Consequently the index stays bounded over this family of different initial curves.

The same family gives positive-time slices. At each fixed initial curve the periodic graph Hessian is a regular fourth-order elliptic operator, so its kernel has dimension at most four by uniqueness of the initial-value equation. In material coordinates the compact-domain quadratic forms depend continuously on time in their common $H^2$ form norm, and their principal coefficient is uniformly positive on a short interval. The min-max principle then keeps the index below its initial value plus the initial nullity for sufficiently short times on that particular flow. Since $U$ and $U'$ are continuous, each curve admits a small positive time with $U$ at least half its initial value and $U'<0$. The times can depend on the curve.

## Equivalence on a single global flow

**Theorem.** For one smooth closed global flow the following are equivalent.

1. $L(t)\le C(1+t)^{1/4}$ for a trajectory-dependent $C$ and all $t\ge0$.
2. $I(t)$ is bounded over the trajectory.
3. $I(t)$ is bounded on the set of positive times with $U'(t)\ge0$ and $U(t)=\max_{0\le s\le t}U(s)$.

To prove the first implication let $M_{\mathrm{phys}}=\max |k|$ in physical units. By (2) the form is nonnegative on the orthogonal complement of the Fourier modes $|2\pi n/L|<7^{1/4}M_{\mathrm{phys}}$. Therefore $I\le C(1+LM_{\mathrm{phys}})$. The dilation virial inequality $DL^3\ge4\pi^2E^2$ gives $(1/E)'\ge4\pi^2/L^3$. Under (1) of the list this integrates to $E(t)=O(t^{-1/4})$. We record the dissipation estimate needed to pass from energy to the pointwise curvature.

For $0<s<t$ set $e=E(s)$. The physical rate satisfies $D'\le C[(ED)^{2/3}+E^{1/4}D^{3/4}]D$. Choose $q\in[s,t]$ with $D(q)\le e/(t-s)$ by $\int_s^t D\le e$. On any interval with $D\ge e^5$, the rate inequality and $E\le e$ imply $(D^{1/4})'\le C e^{1/4}D$. If $D(t)>e^5$, integrate from $q$ when there is no intervening crossing of $e^5$, and otherwise from the last crossing. Using $\int D\le e$ and including the case $D(t)\le e^5$ gives
$$
 D(t)\le C\big(e^5+e/(t-s)\big).
$$
With $s=t/2$ this gives $D(t)=O(t^{-5/4})$. The stress bound $M_{\mathrm{phys}}^6\le 2^{24}ED$ yields $M_{\mathrm{phys}}=O(t^{-1/4})$. Thus $I$ stays bounded at large times and on each compact time interval by smoothness. [Dissipation rate](../ForcePersistence/ForceDissipationPersistence.md) · [Physical virial inequality](../../LengthGrowth/ActualFlow/SharpVirial.lean)

The second property implies the third by restriction. If $U$ were unbounded, the first positive hitting times of successively larger levels would be increasing records with $U'\ge0$. Their indices would diverge by (3). Thus the third property implies $U\le K$ for some finite $K$. For every time $t$ with $R=L(t)>2L(0)$ choose $0<s<t$ with $L(s)=R/2$. The identities $|L'|^2\le2ED=-(E^2)'$ and $U(s)\le K$ give $(R/2)^2\le(t-s)E(s)^2\le t(2K/R)^2$. This gives the first property, including the early bounded lengths. [Earlier length–energy equivalence](../../LengthGrowth/ActualFlow/GrowthEquivalence.lean)

**If the limiting energy is positive.** Suppose a trajectory satisfies $E(t)\to e_\infty>0$. Then $L(t)\to\infty$. Otherwise choose disjoint unit time intervals beginning at arbitrarily late times with $L$ bounded there initially. The length secant inequality just used bounds $L$ throughout those intervals and the virial gives a uniform positive lower bound on $D$, contradicting $\int D<\infty$. The rescaled time $d\zeta=E^2 L^{-2}\,dt$ has infinite total length since $L(t)\le L(0)+E(0)\sqrt{t}$, whereas $\int d\,d\zeta=\tfrac18\log(E(0)/e_\infty)<\infty$. Consequently all sufficiently late times outside a set of finite $\zeta$-measure satisfy $d\le d_0$ and $I(t)\ge c(EL)^{1/3}$ by the small-$d$ case of (3).

The estimates count negative directions on individual slices of a genuine flow. The PDE prescribes the actual velocity $-FN$. The variational index gives no lower bound for its projection onto those directions over time. The argument supplies neither boundedness of the index on every trajectory nor a trajectory on which the index is unbounded.
