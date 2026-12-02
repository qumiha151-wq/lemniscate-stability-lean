# Embedded, nonconvex homothetic expanders of the free elastic flow

For every sufficiently large integer $m$, the Andrews–Wheeler jellyfish with seam angle $\pi/m$, traversed once, is a smooth **embedded closed** homothetic expander with exactly $2m$ simple inflection points. In particular, there are infinitely many geometrically distinct embedded, nonconvex expanders. Their angular rate is zero.

Andrews and Wheeler establish the smooth immersed expander, positivity of its dilation rate, and curvature monotonicity on its fundamental arc. The embeddedness conclusion follows from their estimates by the argument below. [Andrews–Wheeler, *Jellyfish exist*, §§2.1, 2.5–2.6](https://arxiv.org/html/2601.21227v1#S2)

## Injectivity on the fundamental arc

Use their coordinates $G_\epsilon=(x_\epsilon,y_\epsilon)$, initially at $(0,0)$, with tangent $(-\sin\theta_\epsilon,\cos\theta_\epsilon)$. The center is $O_\epsilon=(-1/\epsilon,0)$. Write $L_\epsilon$ for the arc length and set $g_\epsilon(t)=G_\epsilon(L_\epsilon t)$ for $0\le t\le1$. Lemma 2.3 and Proposition 2.11 give $g_\epsilon\to g_0$ in $C^1$ and $L_\epsilon\to L_0>0$. Corollary 2.24 supplies $\epsilon_m\to0^+$ with seam angle $\phi_m=\pi/m$.

Along the base arc, $\cos\theta_0=k_0^2$ and $\sin\theta_0=-2k_0'$ are both nonnegative. Their squares sum to one, so their sum is at least one. The derivative of $g_{0,y}-g_{0,x}$ is therefore at least $L_0$. The same linear coordinate has derivative at least $L_0/2$ on every sufficiently small perturbed arc. This proves injectivity of each arc, including its endpoints. [Base-arc identities and smooth dependence](https://arxiv.org/html/2601.21227v1#S2.SS1)

## Separation by the seam rays

Abbreviate $g=g_{\epsilon_m}$ and $\phi=\pi/m$. The signed distances to the two seam lines, positive on the proposed sector, are

$$d_0(t)=g_y(t),\qquad d_1(t)=\sin\phi\,[g_x(t)-g_x(1)]+\cos\phi\,[g_y(1)-g_y(t)].$$

Indeed, the terminal ray points in direction $(\cos\phi,\sin\phi)$ by the orthogonality of the terminal tangent. The positive choice of radial direction follows from $g_x(1)+1/\epsilon_m>0$ for large $m$. The strict positive sides of both lines meet in the open sector with angular range $(0,\phi)$ around $O_{\epsilon_m}$.

Let $Y(t)=g_{0,y}(t)$. The signed distances converge in $C^1([0,1])$ to $Y(t)$ and $Y(1)-Y(t)$, respectively. Since $Y'(t)=L_0 k_0(L_0t)^2$ and the strictly decreasing $k_0$ has only one zero, $Y$ is strictly increasing. Its endpoint derivatives both equal $L_0>0$.

Choose $\eta\in(0,1/2)$ such that $Y'\ge L_0/2$ on both end intervals of width $\eta$. For large $m$, $d_0'\ge L_0/4$ on $[0,\eta]$ and $d_1'\le-L_0/4$ on $[1-\eta,1]$. Since $d_0(0)=d_1(1)=0$, this yields $d_0>0$ on $(0,\eta]$ and $d_1>0$ on $[1-\eta,1)$. On $[\eta,1]$ the function $Y$ has a positive minimum. On $[0,1-\eta]$ the function $Y(1)-Y$ has a positive minimum. Uniform convergence preserves those strict lower bounds for large $m$. Thus every interior point of the perturbed fundamental arc lies strictly in the open sector. Each endpoint lies on its own seam ray, away from the center.

## Closure and inflection count

The $2m$ arcs of Proposition 2.26 occupy the consecutive sectors $j\pi/m<\arg(z-O_{\epsilon_m})<(j+1)\pi/m$ for $0\le j<2m$, cyclically. Their interiors are pairwise disjoint. On each seam ray there is exactly one common endpoint of the adjacent arcs. Since each arc is injective, the resulting map of the parameter circle is injective. Compactness and the known smooth regularity give a smooth embedding. The total change of argument around the center is $2\pi$, so the center lies inside the Jordan curve.

On the first arc, the initial curvature is $1$ and the terminal curvature tends to $-1$. Lemma 2.27 gives $k_\epsilon'<0$ on the interior. There is precisely one simple curvature zero on this arc. Each reflected arc retains that count, and the seams have nonzero curvature. Hence there are exactly $2m$ simple inflections. [Dihedral closure and curvature monotonicity](https://arxiv.org/html/2601.21227v1#S2.SS6)

## The positions approach a circle with a strict limiting length excess

Translate the center to zero and multiply by $\epsilon_m$. On the first arc the normalized position is $(1,0)+\epsilon_m g_{\epsilon_m}(t)$, and the remaining arcs are its orthogonal images. The entire normalized Jordan curve lies in $1-C\epsilon_m\le |z|\le1+C\epsilon_m$, with $C$ independent of $m$. Because the curve surrounds zero, each radial half-line meets it. Thus its Hausdorff distance from the unit circle tends to zero, and its enclosed area tends to $\pi$.

Parametrize the whole normalized curve at constant speed on $[0,1]$, starting on the first seam. For $t$ between $j/(2m)$ and $(j+1)/(2m)$, its angle and $2\pi t$ lie in the same closed sector of width $\pi/m$, using a continuous lift on the last sector. The chord inequality and the annulus estimate bound its distance from $(\cos(2\pi t),\sin(2\pi t))$ by $C\epsilon_m+\pi/m$. Thus these parametrizations converge uniformly. The closed enclosed domains contain the disk of radius $1-C\epsilon_m$ and lie in the disk of radius $1+C\epsilon_m$.

Put $Y_*=Y(1)=\int_0^{L_0}k_0^2\,ds$. Lemma 2.23 gives $\phi(\epsilon)/\epsilon\to Y_*>0$. The normalized perimeters $2m\epsilon_m L_{\epsilon_m}$ converge to $2\pi L_0/Y_*$, strictly greater than $2\pi$ because $k_0^2<1$ throughout the interior. This excludes $C^1$ convergence of those parametrizations. Their isoperimetric ratios converge to $(L_0/Y_*)^2>1$. With $\mathcal L_m$ the full curve length, one also has $\mathcal L_m\int k_m^2\,ds\,/\,m^2\to4 L_0Y_*$, by convergence of the fundamental arc in curvature and exact replication. [Seam-angle derivative](https://arxiv.org/html/2601.21227v1#S2.SS5)

Each free flow in this family remains embedded for all time, since it evolves by positive dilation. Its large-time coefficient $C_m=\lim_{t\to\infty}L_m(t)/t^{1/4}$ grows as a fixed positive constant times $\sqrt m$. Initial dilations leave $C_m$ unchanged. Hence embeddedness throughout the evolution, even combined with turning number one and a fixed initial length, does not give a universal upper bound for this coefficient. Every individual example here still has fourth-root growth. [Length-growth calculation in the separate LengthGrowth project](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/research/remaining-open-problems/OpenProblems/LengthGrowth/Research/JellyfishLengthCoefficient.md)

## Formal verification

The proof of the embedded-expander theorem above uses the published Andrews–Wheeler existence and smooth-dependence results. The following geometric steps have separate Lean proofs.

- On the actual parameter circle, half-open arc labels cover every point, including the last seam. Injective arcs in disjoint open sectors with distinct seam images outside all interiors give an injective closed curve. A continuous injection of that compact parameter circle into a Hausdorff space is a closed topological embedding. [Parameter-circle gluing](../../SolitonClassification/JellyfishSectorCircle.lean)
- Uniform convergence of a signed seam distance and its derivative preserves strict interior positivity from a transverse endpoint and a strictly increasing limiting distance. Applied after reversing the parameter, the same theorem handles the terminal seam. A uniform positive derivative margin for one linear coordinate gives injectivity of the whole perturbed arc. The trigonometric derivative margin of the base arc is also verified. [Stability under perturbation](../../SolitonClassification/JellyfishArcStability.lean)
- For points in the plane relative to the homothety center, positivity of the two signed seam distances places the principal argument strictly between the two seam angles of the first wedge. Angular labels then separate the cyclic wedges and seams and imply injectivity on the parameter circle. [Planar sectors and angular labels](../../SolitonClassification/JellyfishWedgeSigns.lean)

Instantiating these Lean results with the published differential-equation branch, reflecting all its arcs in Lean, and formally deriving the limiting length and area remain outstanding. The full embeddedness and inflection-count conclusions here are mathematical deductions from the published branch.
