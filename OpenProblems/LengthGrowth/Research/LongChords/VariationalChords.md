# Sublinear growth of the mean chord at large intrinsic distances

[Lean verification of the three conclusions](../CoherentArcs/README.zh.md) uses scalar total variation for each projection. The vector-field argument below gives a separate analytic proof.

Consider a smooth free elastic flow $X$ of closed immersed plane curves. Use arclength $s$, unit tangent $T$, normal $N$, signed curvature $k$, and write
$$
 e=k^2/2,\quad p=k_s,\quad S=(e^2+p^2)^{1/2},\quad
 F=k_{ss}+ek,\quad E=\int e,\quad D=\int F^2 .
$$
All integrals without a domain are over one period in arclength. The velocity is $-FN$ in normal gauge, so $E'=-D$ and $L'=\int kF$. We prove an estimate on any finite interval. The constants are absolute.

At final time $t>0$, put
$$
 r=t^{1/4},\qquad R=\sup_{0<\tau\le t}\tau^{1/4}E(\tau),\qquad L_0=L(0).
$$
Then for every $H\ge1$ the arclength lift at time $t$ satisfies
$$
 \boxed{\displaystyle
 \int_0^{L(t)}\frac{|X(s+Hr)-X(s)|}{Hr}\,ds
 \ \le\ C\big(L_0+H^{-2/3}Rr\big).}                                      \tag{1}
$$
In particular if $L(t)\ge c Rr$ on a sequence of times tending to infinity with $L(t)\to\infty$, then the normalized mean chord ratio tends to zero along every diverging sequence of $H$. This rules out predominantly straight transport at those scales, including aligned long trains of a translating elastica period with nonzero displacement. It allows repeated compact turns and does not establish the fourth-root length bound.

## A geometric maximum over vector fields

For constants $a\ge1$ and $\lambda>0$ put $\mu=e+\lambda$. At each time $\tau$ consider
$$
 A=\max_{|\xi|\le1}
 \int\left(\xi\cdot T-\frac{a}{2\mu}|\xi_s|^2\right),
$$
over periodic $H^1$ vector fields. Write $Z=a\xi_s/\mu$ for a maximizer. Then
$$
 Z_s=b\xi-T,\qquad 0\le b\le1,\qquad b(1-|\xi|)=0,\qquad
 A=\int b+\frac1{2a}\int\mu |Z|^2 \le L.                             \tag{2}
$$
In particular $Z$ is Lipschitz with constant at most $2$.

Here are details of the variational assertion. Use the new coordinate $du=\mu\,ds$ and $g=T/\mu$. The objective becomes $\int(\xi\cdot g-a|\xi_u|^2/2)\,du$. First subtract the penalty $\tfrac n2\int(|\xi|-1)_+^2\,du$ and maximize on all of $H^1$. The derivative term and the penalty bound any maximizing sequence in $H^1$, so weak compactness and uniform convergence along a subsequence give a maximizer. Its equation is
$$
 a\xi_{uu}+g=n(|\xi|-1)_+\,\xi/|\xi|,
$$
with the right side zero inside the unit ball. The right side is continuous, so the equation holds classically. At a maximum of $|\xi|^2$ above $1$, taking the dot product with $\xi$ shows $n(|\xi|-1)_+\le\|g\|_\infty$. Thus these maximizers are bounded in $W^{2,\infty}$ for $n\ge1$ with the curve, $a,\lambda$ fixed. Taking a $C^1$ limit along a subsequence and using weak-star compactness of the nonnegative scalar multiplier gives a maximizer under the constraint with $a\xi_{uu}+g=B\xi$, where $B\ge0$ is zero off the contact set. On $|\xi|=1$ the identity $\xi\cdot \xi_{uu}=-|\xi_u|^2$ holds almost everywhere, by twice using the vanishing of the derivative on a level set. Consequently $B\le |g|$. Returning to $s$ gives (2) with $b=\mu B$, where the formula for $A$ follows by integration by parts. Only the existence of one such maximizer at each time is needed.

The objective in a fixed periodic material coordinate $x$, writing $h=|X_x|$, is
$$
 \int \left(\xi\cdot X_x-\frac{a|\xi_x|^2}{2\mu h}\right)\,dx .
$$
On a compact time interval the maximizers have uniformly bounded $H^1$ norm by (2) and the smooth positive metric. Taking competitors from each endpoint of a time interval proves local Lipschitz continuity of $A$. At a differentiability time, holding a maximizer fixed in material coordinates gives the derivative of $A$, since the maximum touches that differentiable competitor from above. In this calculation both $a$ and $\lambda$ are fixed.

## Differential estimate

The normal-flow identity
$$
 \partial_\tau(\mu\,ds)
 =\big(-F^2+(pF-kF_s)_s+\lambda kF\big)\,ds
$$
follows from $k_\tau=-F_{ss}-k^2F$ and $\partial_\tau ds=kF\,ds$. Write $Z_T=Z\cdot T$, $Z_N=Z\cdot N$ and $G=\int|Z|^2F^2$. Differentiating gives
$$
 aA'=-G/2+\int\mu Z_N F+
 \frac12\int |Z|^2\big((pF-kF_s)_s+\lambda kF\big).
$$
Since $b Z\cdot\xi=0$ almost everywhere, $Z\cdot Z_s=-Z_T$. In particular the second derivative of $|Z|^2$ involves no derivative of the multiplier $b$. Integrating by parts twice gives
$$
 aA'=-G/2+\int\left[
  (3e+\lambda)Z_N+2pZ_T-k(1-b\xi\cdot T)
                      +\frac{\lambda k}2 |Z|^2\right]F .            \tag{3}
$$

We need two estimates exploiting $|S_s|\le|F|$, which follows from the stress identity $(eT+pN)_s=FN$. First,
$$
 \int S\le C(E+L^{2/3}D^{1/3}).                                      \tag{4}
$$
Indeed for $d>0$ the pointwise inequality $S\le d+e+p^2/(S+d)$ holds. Integration by parts yields
$$
 \int\frac{p^2}{S+d}
 \le\int |k|\left(\frac{2|F|}{S+d}+\frac{|k|e}{S+d}\right)
 \le C d^{-1/2}\sqrt{LD}+2E .
$$
Take $d=(D/L)^{1/3}$, with a limit if $D=0$.

For the second estimate use the centered Hardy–Littlewood maximal operator $M$ on the arclength lift. For any $0<\varepsilon<1/4$ there exists $C_\varepsilon$ such that
$$
 S(x)|Z(x)|^2>C_\varepsilon a
 \quad\Longrightarrow\quad S(x)\le 8\varepsilon M(|Z|\,|F|)(x).       \tag{5}
$$
Indeed put $h=S(x)$, $z=|Z(x)|$ and take the interval $[x,x+\varepsilon z]$. On it $Z\cdot Z(x)/z\ge z/2$. If $S$ stays within $[h/2,2h]$ on that interval, then $\int_x^{x+\varepsilon z} e\ge c h\varepsilon z$ provided $\varepsilon z\sqrt h\ge1$. To verify this last point rescale by setting $y=\sqrt h(s-x)$ and $u=k/\sqrt h$. On each unit interval in the new coordinate, $1/2\le(u^4/4+u_y^2)^{1/2}\le2$. Thus $|u_y|\le2$, and $\max|u|\ge1/8$, since otherwise $u_y$ would have constant sign and magnitude exceeding $1/3$ there. Hence the integral of $u^2$ is bounded below by an absolute positive constant on each such interval. Whole unit intervals cover at least half of the rescaled interval. Now use the projection of $\xi_s=\mu Z/a$ along $Z(x)$:
$$
 2\ge \frac{z}{2a}\int_x^{x+\varepsilon z}e\ge c\varepsilon h z^2/(2a).
$$
The hypothesis in (5) excludes this for $C_\varepsilon$ sufficiently large, since $a\ge1$. Thus $S$ leaves $[h/2,2h]$ before the end. The stress derivative bound gives $h/2\le\int_x^{x+\varepsilon z}|F|$, and $|Z|\ge z/2$ on that interval gives (5).

The maximal operator has an absolute $L^2$ bound on a period, independent of that period. For instance, radii at most a period are handled by the real-line maximal theorem on three adjacent copies extended by zero, and larger radii by a constant times the full-period average. On the set in (5), Cauchy–Schwarz now bounds $\int S |Z|\,|F|$ by $C\varepsilon G$. On its complement the bound is $(C_\varepsilon a D\int S)^{1/2}$. In (3) the terms containing $\lambda$ are bounded above in total by $G/4+C\lambda^2(L+aA)$ using $\int k^2|Z|^2\le4aA$. The other integrals have absolute value at most $5\int S|Z|\,|F|+C\sqrt{ED}$. Choose a fixed $\varepsilon$ small enough to absorb the maximal operator contribution with $G/8$. By (4) we obtain
$$
 A'+G/(8a)\le C\left[
 \lambda^2(A+L/a)+a^{-1/2}\big(\sqrt{ED}+L^{1/3}D^{2/3}\big)\right]. \tag{6}
$$

## Time integration and chords

On every dyadic interval $[\sigma/2,\sigma]\subset(0,t]$,
$$
 \int_{\sigma/2}^{\sigma}\sqrt{ED}\,d\tau
 \le\sqrt{\sigma}\,E(\sigma/2)\le C R \sigma^{1/4},
 \qquad
 \int_{\sigma/2}^{\sigma}D^{2/3}\,d\tau
 \le \sigma^{1/3}E(\sigma/2)^{2/3}\le C R^{2/3}\sigma^{1/6}.
$$
Summing and using $|L'|\le\sqrt{2ED}$ gives $\sup_{[0,t]}L\le L_0+CRr$ and
$$
 \int_0^t L^{1/3}D^{2/3}\,d\tau
 \le C(L_0+Rr)^{1/3}(Rr)^{2/3}\le C(L_0+Rr).
$$
Choose the constant $\lambda=r^{-2}$. Then $\lambda^2t=1$. By (6), the integrating factor and $A(0)\le L_0$ give
$$
 A(t)\le C(L_0+a^{-1/2}Rr).                                         \tag{7}
$$

For $l=Hr$ put $d(s)=(X(s+l)-X(s))/|X(s+l)-X(s)|$ whenever the denominator is nonzero and $d(s)=0$ otherwise. At time $t$, the field
$$
 \xi(s)=l^{-1}\int_{s-l}^s d(y)\,dy
$$
satisfies $|\xi|\le1$, $|\xi_s|\le2/l$, and $\int\xi\cdot T=\int |X(s+l)-X(s)|/l$ by Fubini and periodicity. Hence this chord integral is at most $A(t)+2aL(t)/H^2$. Use (7) and choose $a=H^{4/3}$ to finish (1).

## A second application to coherent subarcs

At the same terminal time, take any collection of disjoint intrinsic subarcs of length at least $Hr$ on each of which the endpoint displacement is at least $c$ times its arclength, with $0<c\le1$. Their total length is at most
$$
 C c^{-1}\big(L_0+Rr\,(cH)^{-2/3}\big)
$$
for $cH\ge4$. Indeed, on each arc multiply its fixed unit chord direction by a piecewise linear cutoff rising from $0$ to $1$ in $cHr/4$ and falling to $0$ over the same distance at the far end. Extend by zero elsewhere. The integral against $T$ is at least $c/2$ times the total selected length, while the field has derivative at most $4/(cHr)$. Apply (7) to it with $a=(cH)^{4/3}$.

This proof uses only space integrals and a time-dependent variational maximum. It does not require choosing or differentiating moving inflection points. The [formal proof](../CoherentArcs/README.zh.md) obtains all three bounds by a scalar projection argument. The vector-field calculation here explains a different route to the same estimates.
