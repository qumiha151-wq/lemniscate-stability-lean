# Which local integrals does the closed planar free elastic flow conserve?

This manuscript gives a paper proof that a smooth integral of position, tangent, curvature and finitely many arclength derivatives of curvature, conserved for every closed initial curve of one prescribed rotation number, is a constant multiple of rotation number on all closed immersions. Lean verifies two steps, the exact fourth-order graph velocity in section 1 and the continuous weighted contraction test in section 5. The variational order reduction, gluing of the normal first variation and recovery of the winding term are proved in the text. The unconditional quartic-root length bound remains open. [Lean proofs of the two steps](../../LengthGrowth/ActualFlow/GraphConservationChecks.lean)

Let $X:S^1\to\mathbb R^2$ be a smooth oriented immersion, $T=X_s$ its unit tangent, $J$ counterclockwise rotation by $\pi/2$, $N=JT$, and $T_s=kN$. The free elastic flow has normal velocity
$$
  X_t\cdot N=-F,\qquad F=k_{ss}+\tfrac12k^3.
$$
The rotation number is $\operatorname{rot}(X)=\deg(T)=(2\pi)^{-1}\oint k\,ds$. For background on this flow and its long-time length question, see [Miura and Wheeler](https://arxiv.org/abs/2404.12619).

## Theorem

Fix $m\geq 0$ and a smooth function $\Phi:\mathbb R^2\times S^1\times\mathbb R^{m+1}\to\mathbb R$. Consider the same functional on every oriented, smooth, closed immersed plane curve,
$$
 I[X]=\oint\Phi(X,T,k,k_s,\ldots,\partial_s^m k)\,ds.
$$
Assume that for every such initial curve, the derivative of $I$ along its smooth free elastic flow vanishes at the initial time. Then there is a real constant $c$, independent of the curve, such that $I[X]=c\,\operatorname{rot}(X)$ on every such immersion. Conversely, these multiples are conserved. In particular the conclusion applies to every functional of the displayed form conserved on every smooth closed solution.

The order is arbitrary but finite. The hypotheses allow dependence on position and absolute tangent direction. The conclusion concerns the integral on a closed curve. A local graph primitive used in the proof can change by a constant after a turn around the tangent circle.

**Fixed-rotation strengthening.** It suffices to impose the initial conservation hypothesis on all smooth closed immersions with one prescribed rotation number $d\in\mathbb Z$, including $d=0$. The same conclusion then holds on every rotation class.

## 1. Localization on a graph

Choose an oriented orthonormal frame in which an oriented arc has increasing first coordinate and write $X=(x,u(x))$. Put $u_j=\partial_x^j u$, including $u_0=u$, $p=u_1$, and $b=(1+p^2)^{1/2}$. Then
$$
 ds=b\,dx,\quad T=(1,p)/b,\quad N=(-p,1)/b,\quad k=u_2/b^3,\quad \partial_s=b^{-1}\partial_x.
$$
At fixed graph coordinate $x$, the velocity $(0,u_t)$ has normal part $u_t/b$. Thus $u_t=P=-bF$. Applying $b^{-1}\partial_x$ twice gives
$$
 P=-b^{-4}u_4+10p\,b^{-6}u_2u_3+
      (\tfrac52-15p^2)b^{-8}u_2^3.                                    \tag{1}
$$
Indeed $k_s=b^{-4}u_3-3p\,b^{-6}u_2^2$, and
$k_{ss}=b^{-5}u_4-10p\,b^{-7}u_2u_3+(-3b^{-7}+18p^2b^{-9})u_2^3$.
This graph motion differs from the purely normal parametrization by a tangential velocity, which preserves a geometric integral on a closed curve.

Write the graph integrand as $G(x,u_0,\ldots,u_n)\,dx$, initially with $n=m+2$. Use the total derivative and Euler derivative
$$
 D=\partial_x+\sum_{j\geq0}u_{j+1}\partial_{u_j},\qquad
 Q=\mathcal E(G)=\sum_{j=0}^n(-D)^jG_{u_j}.
$$
Every sum acts on functions of finitely many variables. Conservation implies the identity of differential functions
$$
                      \mathcal E(QP)=0.                               \tag{2}
$$
Here is a localization justification that uses closed initial data. Vary a graph by $u+\epsilon h$ with $h$ compactly supported in the interior of the arc, leaving the remainder of the immersion fixed. For each member, the value at time zero of the derivative along the flow is zero. Use the graph coordinate on the same fixed $x$-interval and subtract the time derivatives for the two initial curves. The velocities, their jets and any tangential endpoint terms agree on collars of the endpoints and on the unchanged exterior at time zero. The time derivative of the graph contribution is $\int\sum_j G_{u_j}D^jP\,dx$. Integrating by parts replaces it by $\int QP\,dx$ up to endpoints, and the endpoint terms also cancel in the subtraction. Differentiating with respect to $\epsilon$ gives $\int\mathcal E(QP)h\,dx=0$.

The fundamental lemma gives (2) on the arc. All finite graph jets can be prescribed at an interior point of a closed immersion. Take an existing graph patch and add a polynomial multiplied by a smooth cutoff equal to one near the point and zero near the endpoints. This realizes the assigned finite jet while preserving immersion since the first coordinate remains $x$. Translation of the starting curve places the patch at any chosen coordinates. Thus the jet variables in (2) can be varied independently. This step uses the category of immersed curves.

## 2. Reduction of derivative order

For a differential function $H$ define its linearization $\ell_H(v)=\sum_jH_{u_j}D^jv$ and its formal adjoint $\ell_H^*(v)=\sum_j(-D)^j(H_{u_j}v)$. The product rule gives $\mathcal E(QP)=\ell_Q^*(P)+\ell_P^*(Q)$. Furthermore $\ell_Q=\ell_Q^*$. Indeed the two mixed first variations of $\int G\,dx$, tested on independently chosen compactly supported variations, agree. Integration by parts yields this operator identity on the interior. A cutoff equal to one near any given point permits substitution of the local function $P$. Consequently
$$
                      \ell_Q(P)+\ell_P^*(Q)=0.                         \tag{3}
$$
The principal-symbol reasoning for high-order conservation laws has a general analogue in [Igonin's work](https://arxiv.org/abs/nlin/0203051). The following calculation gives the needed order reduction explicitly.

Suppose $n\geq1$. The order of $Q$ is at most $2n$ and
$$
             Q_{u_{2n}}=(-1)^nG_{u_nu_n}.
$$
Only $(-D)^nG_{u_n}$ can reach this order. In the first term of (3), only $Q_{u_{2n}}D^{2n}P$ contains $u_{2n+4}$; its coefficient is $-b^{-4}Q_{u_{2n}}$. In the second term only $D^4(P_{u_4}Q)$ reaches it, with the same coefficient. To see this even when $n=1$, the coefficients $P_{u_4},P_{u_3},P_{u_2},P_{u_1}$ in (1) have orders at most $1,2,3,4$, respectively. Applying their respective four, three, two or one total derivatives reaches at most order five in these coefficients. Also $P_{u_0}=0$. Any term with at most three derivatives on $Q$ reaches at most $2n+3$. Since $2n+4\ge6$, these terms never contribute. Differentiating (3) in $u_{2n+4}$ now gives
$$
                  -2b^{-4}(-1)^nG_{u_nu_n}=0 .
$$

For $n\geq2$ this makes $G=A(x,u_0,\ldots,u_{n-1})u_n+B(x,u_0,\ldots,u_{n-1})$. Take a smooth primitive $H$ of $A$ with respect to $u_{n-1}$, for instance by integration from zero. Then $G-DH$ has order at most $n-1$. The Euler derivative of $DH$ vanishes, as is also seen by varying its integral at fixed endpoints with compact support. Thus $Q$, and hence (3), remains exactly the same for the lower-order representative. Induct down to $n=1$. The same leading-coefficient computation at $n=1$ shows that the remaining integrand is $A(x,u)p+B(x,u)$, and therefore
$$
                      Q=B_u-A_x.                                      \tag{4}
$$
This also includes densities of order zero by taking $A=0$. No global primitive on the tangent circle was chosen.

## 3. The coordinate-independent first variation

For a compactly supported normal variation $\zeta N$ on the graph, passage to fixed $x$ gives $\delta u=b\zeta$. Since $ds=b\,dx$, (4) reads
$$
                         \delta I=\int q_e(X)\,\zeta\,ds.              \tag{5}
$$
Here $e$ is the first frame direction and $q_e$ is a smooth function of position alone. The graph representation works for every tangent with $T\cdot e>0$. For two frames with intersecting open tangent semicircles, take an arc through any prescribed position having tangent in their intersection. The first variations computed in the two frames coincide for all compactly supported $\zeta$. By (5) and the fundamental lemma their coefficients agree at that position. Any two directions are joined by a chain of such overlapping semicircles, so all $q_e$ give one global smooth function $q:\mathbb R^2\to\mathbb R$. A partition of unity along the immersed parameter circle now proves (5) for an arbitrary normal variation, with $q$ in place of $q_e$. A tangential variation contributes zero by reparametrization invariance.

Take for initial curve the counterclockwise circle of center $z$ and radius $R$. It has $k=1/R$, so its normal velocity is the nonzero constant $-1/(2R^3)$. The conservation hypothesis and (5) imply $\int_{\partial B_R(z)}q\,ds=0$. Divide by the circumference and let $R$ decrease to zero to get $q(z)=0$ at each $z$. The first variation of $I$ thus vanishes in every direction at every oriented closed immersion.

## 4. Recovery of the winding term

It follows that $I$ is constant on each smooth regular homotopy class. The [Whitney–Graustein classification](https://www.numdam.org/item/CM_1937__4__276_0/) identifies these classes by the integer rotation number. Denote their values by $a_d$, $d\in\mathbb Z$. One may use the smooth form of the classification. A regular homotopy that is only $C^1$ in the curve parameter can be approximated by a smooth regular homotopy relative to its smooth endpoints, because nonvanishing of the curve derivative is an open condition on the compact cylinder.

For additivity, take a positively oriented smooth oval with a short straight segment through a basepoint. Reflection in the line of that segment gives a negative loop with the same based oriented straight germ. Parametrize both by arclength beginning at the basepoint. Any prescribed word in these loops can be concatenated into a smooth closed immersion, since all germs at the joins are the same oriented straight line. Both the integral and the rotation number add across the joins. The concatenation with signs $+,-,+$ has rotation $1$, so $2a_1+a_{-1}=a_1$. The concatenation $+,-$ then gives $a_0=0$. Repeating a positive or negative loop yields $a_d=d a_1$ for every integer $d$. Finally total signed curvature equals $2\pi\deg(T)$, which proves the converse. This establishes the theorem.

If $\Phi$ is independent of position, dilation provides a separate check and gives a direct formula for $c$. Along $X\mapsto\lambda X$, the integral is constant by its vanishing first variation. The $j$-th arclength derivative of curvature scales by $\lambda^{-j-1}$. Uniform Taylor expansion at zero curvature jets, followed by $\lambda\to\infty$, gives
$$
 I[X]=\lambda\oint\Phi(T,0)\,ds+\oint\partial_k\Phi(T,0)k\,ds
       +O_X(\lambda^{-1}).
$$
The coefficient of $\lambda$ must vanish for this curve. The constant term is a pullback integral of a one-form on $S^1$. Hence
$$
              c=\int_0^{2\pi}\partial_k\Phi((\cos\theta,\sin\theta),0)\,d\theta.
$$
This accounts directly for the possibility of a nonzero global period of a locally exact expression in tangent-angle charts.

## 5. Initial data of one prescribed rotation number

Fix $d$. The localization in section 1 works inside this rotation class. Start with any closed representative of $d$ and a graph patch through the chosen position, placing it by a rigid motion. Interpolate linearly between the initial graph and the graph with the assigned jet, keeping the endpoint collars fixed. Throughout this interpolation the first graph coordinate is $x$, so the resulting closed curves are regularly homotopic and all have rotation $d$. The same argument applies to compactly supported test variations. Equations (2)–(4) consequently hold on the full graph jet space even under the restricted hypothesis. Formula (5) is then an identity for *every* curve, since it follows by evaluating that jet identity.

Choose a smooth closed immersion $Y$ of degree $d$ such that $\oint k_Y^3\,ds_Y\ne0$. For $d\ne0$ any appropriately oriented $|d|$-fold circle works. For $d=0$, use the positively oriented convex oval with a straight base germ from section 4. Its curvature is nonnegative and positive somewhere, giving $C=\oint k^3 ds>0$. Reflect a second copy in the line of the germ and dilate it by a factor $\lambda\ne1$, $\lambda>0$, around the basepoint. It has the identical oriented straight germ in arclength coordinates and signed-curvature integral of order three equal to $-\lambda^{-2}C$. Concatenation with the first oval has degree zero and cubic integral $(1-\lambda^{-2})C\ne0$.

For each $z\in\mathbb R^2$ take initial data $z+\epsilon Y$, $\epsilon>0$. The normal force scales as $F_\epsilon=\epsilon^{-3}F_Y$ and arclength as $ds_\epsilon=\epsilon\,ds_Y$. Conservation in the selected class, applied through (5), gives
$$
  0=\oint q(z+\epsilon Y) F_Y\,ds_Y
     \longrightarrow q(z)\oint F_Y\,ds_Y
     =\tfrac12 q(z)\oint k_Y^3\,ds_Y.
$$
The last equality uses periodicity of $k_{Y,s}$. The choice of $Y$ gives $q(z)=0$ for every $z$. Section 4 now applies to all regular homotopies and proves the strengthening.

## Consequence for the length question

The integral tests supplied by the Euclidean symmetries can also be checked directly on the curvature mode. In purely normal parametrization put
$$
 W=\tfrac12 k^2T+k_sN,\qquad E=\tfrac12\oint k^2\,ds,\qquad L=\oint ds.
$$
The Frenet equations give $W_s=FN=-X_t$. Periodicity and integration by parts give $\oint X_t\,ds=0$, $\oint JX\cdot X_t\,ds=0$ and $\oint X\cdot X_t\,ds=E$. At each slice the field $Z=-(E/L)kN$ satisfies all three identities as well. Indeed $kN=T_s$, $\oint JT\cdot T\,ds=0$ and $\oint T\cdot T\,ds=L$. These three tests therefore allow this field at the level of their linear velocity constraints. The actual velocity is fixed by the flow equation.

Pairs of opposite turns can accumulate in arbitrarily large number within a single rotation class of immersed curves. The theorem shows that a universally conserved integral in the stated class supplies no additional information about the number of such pairs on an individual orbit. It leaves open whether the evolution dynamically excludes their repeated appearance at long times. In particular the unconditional quartic-root upper bound and the construction of a violating closed flow both remain open here. Monotone quantities, nonlocal information and nonsmooth crossing counts fall outside the hypothesis.


