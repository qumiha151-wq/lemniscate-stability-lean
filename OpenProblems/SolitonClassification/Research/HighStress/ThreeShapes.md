# Three reflection-symmetric shapes for each coprime pair

We consider immersed closed similarity profiles of the planar free elastic flow. Normalize the generator to $a^2+b^2=1$, $a>0$, and put its center at zero. As in [the phase construction](SelectedEccentricity.md), let
$$
 S=\tfrac12 k^2 T+k_s N_{\rm left},\qquad A^2=\max|S|,\qquad
 w=|S|/A^2.
$$
Choose the orientation so that the turning number $N$ is positive. A geometric period repeats the position and the oriented frame. A support period repeats the curvature, its derivative, and the position in the moving frame. Count each on a half-open interval. A primitive profile is taken over its shortest geometric period. We count shapes up to plane similarities, including reflections, and reparametrization. A mirror symmetry means invariance under reflection in a line.

**Theorem.** Fix $N\ge1$ and $0<\delta<t_*^2$, with $t_*$ the [selected axis ratio](SelectedEccentricity.md). Consider primitive profiles of turning number $N$ with $A\ge A_0$ and $\min w\ge\delta$. For a sufficiently large threshold $A_0=A_0(N,\delta)$ the following hold.

1. The number of inflections is $2M$ for an integer $M$ coprime to $N$. All are simple. **No symmetry is required.**
2. For each sufficiently large $M$ coprime to $N$, there are **exactly three shapes with a mirror symmetry**. All three are pure expanders. One has a circular limit and two have the same noncircular limiting ellipse. The limits refer to $X/A$ as $M\to\infty$, after choice of initial point and rigid motion.
3. The order of the plane rotation group of the circular-limit shape is $M$. For the elliptic-limit shapes its order is $1$ if $M$ is odd and $2$ if $M$ is even. When $M$ is odd, one elliptic shape has both mirror marks near maxima of the limiting stress, the other has both near minima. When $M$ is even, each elliptic shape has a mirror mark near a maximum, distinguished between the two shapes by the sign of the curvature at that mark in positive orientation.

The assertions about primitive periods and rotation orders also describe the nonsymmetric case outside the short families. The argument does not exclude additional shapes without a mirror. By [the stress gap](StressGap.md) the same classification of symmetric shapes holds with the stress condition replaced by $\min |S|>K A^{2/3}$ for sufficiently large fixed $K=K(N)$. Indeed, for bounded turning, all sequences above this cutoff have a uniform positive lower stress ratio, and that ratio must tend to $1$ or $t_*^2$ along the two alternatives.

For $N=1$, all three are embedded by [the embeddedness theorem](ShortPeriodClassification.md). For any fixed $N$, the [crossing count](CrossingCount.md) is the same for the three shapes.

## 1. A return estimate independent of dimension

Let $z_{i+d}=z_i$ be a finite cycle in a normed real vector space, $d\ge1$. Suppose it lies in a convex set on which a differentiable map $F$ satisfies
$$
 \|DF-I-B\|\le\eta,\qquad B^2=0,\qquad
 \|z_{i+1}-F(z_i)\|\le r .
$$
Here $B$ is one fixed bounded linear map. Write $D=d(1+d\|B\|)$. If $D\eta<1$, then
$$
                 (1-D\eta)\|z_{i+1}-z_i\|\le 2Dr.                    \tag{1}
$$
In particular an exact cycle is constant.

To see this put $u_i=z_{i+1}-z_i$, $H=\max\|u_i\|$. Then
$\|u_{i+1}-u_i-Bu_i\|\le\eta H+2r$. Applying $B$ shows that consecutive $Bu_i$ differ by at most $\|B\|(\eta H+2r)$. Their sum is zero, so every $Bu_i$ has norm at most $d\|B\|(\eta H+2r)$. Consequently consecutive $u_i$ differ by at most $(1+d\|B\|)(\eta H+2r)$. Again the sum is zero, giving (1).

The identity $B^2=0$ has a direct source. Let $\Phi(z,h)$ be a smooth family with a differentiable period $p(z)$ satisfying $\Phi(z,p(z))=z$. At $h_0=p(z_0)$ suppose also $p(\Phi(z,h_0))=p(z)$ near $z_0$. Then $B=D_z\Phi(z_0,h_0)-I$ vanishes on the kernel of $Dp(z_0)$ by differentiating the first identity. Its image lies in that kernel by the second identity.

[Lean proof of (1)](../../SolitonClassification/ShearReturn.lean) · [Lean proof from differentiable periods](../../SolitonClassification/PeriodShear.lean). In using (1) for sequences, $C^1$ convergence to the reference map near a common limit of the cycle points suffices. Choose a small ball and then a large index, so that $\eta$ meets the stated bound.

## 2. Exact periods without a symmetry assumption

Write $\varepsilon=A^{-2}$. The [phase equations](ExponentialPitch.md) give a strictly increasing fast phase $\phi$ of oscillator period $P$. A geometric period advances it by $MP$, with precisely two simple curvature zeros per phase period. Use the slow clock $h=\varepsilon\phi$ up to an additive constant. In the limit the full state $Z=(Y,\Pi)$, with $Y=X/A$ and $\Pi=\sqrt w\, S/|S|$, evolves by
$$
 Y_\sigma=\gamma\Pi,\qquad \Pi_\sigma=-Y/3,\qquad
 dh/d\sigma=|\Pi|^2,\qquad
 c=3\gamma,\quad \omega=\sqrt{\gamma/3}.
$$
On the open set of independent $Y,\Pi$, the time for a complete revolution is
$$
 p(Z)=\frac{\pi}{\omega}\left(|\Pi|^2+\frac{|Y|^2}{c}\right).
$$
This follows by integrating the squared amplitude of the harmonic oscillator. The quantity is conserved. The same formula divided by two gives a period for the state modulo plane rotations, represented by $z=Y/\Pi=x+iy$ and $w=|\Pi|^2$. These formulas hold at circular oscillators too.

Apply [the bounded turning estimates](ShortPeriodClassification.md) and [selection](SelectedEccentricity.md) to any sequence with $A\to\infty$ under the hypotheses. Up to passing to a subsequence the limiting oscillator is nondegenerate and traversed $N$ times. In particular $\varepsilon MP\to Np(Z_0)$, where $Z_0$ is the limiting initial state. This also follows directly by changing clock in the convergent oscillator equations. First derivative convergence of the exact flow maps on fixed intervals of $h$ is proved in Section 1 of [selection](SelectedEccentricity.md). The statement in full variables follows by smooth coordinate changes, using a local lift of the direction. Initial phase may be fixed at zero.

If $d=\gcd(M,N)>1$, pass to a subsequence with this fixed $d$. Take the $d$ states separated by $M/d$ fast periods. This gives an exact cycle of the same map, since the fast coefficients repeat. Every state converges to $Z_0$. The limiting return map is the slow flow at time $(N/d)p(Z_0)$. Use (1) with the period function $(N/d)p$. The first two states must agree exactly for all sufficiently late members. The phase also agrees modulo $P$, so the oriented frame and the full geometric data agree. This contradicts primitivity, proving coprimality. The [Lean theorem for the sampled cycle](../../SolitonClassification/PhaseCoprime.lean) gives this implication under the displayed local return and derivative hypotheses.

For a member of the short families the least support period has one phase period. The rotation of that support must be $2\pi N/M$. The expansion with nonzero first derivative in [the short-period proof](ShortPeriodClassification.md) gives exactly one positive-turn solution for every sufficiently large $M$ with $\gcd(M,N)=1$. Its section has $x=0$ and $b=0$ by reversibility, giving mirror symmetry as explained below.

Outside the short families the least support period fits into the geometric period a bounded number $d'$ of times, by the lower length bound there. Its angle $2\pi N/d'$ approaches an integer multiple of $\pi$ by [the bounded rotation law](BoundedRotationLaw.md). Since there are only finitely many possibilities it is exactly such a multiple at sufficiently large stress. Thus $d'$ divides $2N$ and $M$. Conversely apply (1) to the reduced state at intervals of $M/d$ phase periods, now with $d=\gcd(M,2N)$. The reference period is $(2N/d)p/2$ in reduced coordinates. This is a well-defined smooth function of the reduced state. It gives an exact support return after $M/d$ fast periods, so $d'=d$.

It follows that the least support period advances the frame through $n\pi$ and the phase through $mP$, where
$$
 (n,m)=
 \begin{cases}
  (2N,M),&M\text{ odd},\\
  (N,M/2),&M\text{ even}.
 \end{cases}                                                         \tag{2}
$$
In both cases $\gcd(n,m)=1$. In the second case $N$ is odd. Every support return induces a rotation of the image. Conversely a rotation preserving the image acts by a shift of the arclength on the primitive parametrization, so the number of support repeats equals the order of the rotation group. We justify this lifting fact next.

## 3. Mirror marks

The curvature and the position with frame solve an analytic ordinary differential equation, so the immersion is real analytic. If an isometry preserves its image, cover the original parameter circle by finitely many compact intervals of injectivity. On some open subarc of the transformed immersion the image lies in one of these compact arcs, by the finite closed cover property on an interval. Shrink to avoid its endpoints. The inverse arclength parametrization there identifies the arcs by $s\mapsto \pm s+s_0$. Analytic continuation gives that identity everywhere. For a rotation the sign must be positive, and for a mirror it must be negative, by the nonzero turning number.

The image cannot be a circle at high stress, since circles have fixed stress in the normalization. The center is fixed by every symmetry. In detail, transforming the profile equation by $X\mapsto OX+h$ gives the same dilation, rotation $(\det O)b$, and center $h$. Subtracting the normal equations gives a vector field of the form $\lambda JX+v$ tangent everywhere. A nonzero constant vector would force a closed regular curve onto a line. If $\lambda\ne0$, differentiating the squared distance from the zero of this vector field shows the radius is constant, forcing a circle. Thus $\lambda=v=0$, giving $h=0$ and, in the mirror case, $b=0$. The normalization also fixes the size of a pure expander. A similarity with size factor $l$ changes the dilation coefficient by a factor $l^{-4}$. Two different pure dilation rates on the same image would give a nonzero radial field tangent everywhere, impossible at a point of maximum distance from its center.

A mirror reverses the parameter circle about a fixed point, where $k_s=0$ and $X\cdot T=0$. Conversely, with $b=0$ these two conditions imply a mirror. Reflect across the normal line through zero and reverse arclength about that point. The position, tangent, curvature and curvature derivative coincide there, so uniqueness gives the global symmetry. In the phase variables the two conditions are exactly
$$
                  \phi=0\ \text{or}\ P/2\bmod P,\qquad x=0.             \tag{3}
$$
Indeed $k_s=0$ gives $v=0$, $u=1$ and $T=S/|S|$.

There are exactly two such marks modulo the least support period $\ell$ if any exist. The reduced reversal on the support circle about one mark fixes its opposite point $\ell/2$ away, which therefore also satisfies (3). Two reversals compose into a shift by twice the difference of their marks, necessarily a support period. This excludes further marks. Outside the short families, the phase increment between the two marks is $mP/2$ and the rotation of the stress direction is $n\pi/2$, by reflection and (2). The rotation agrees with the frame rotation between marks because the relative angle is zero at each one.

## 4. Existence and uniqueness for all four markings

We adapt the two-endpoint argument of [selection, Sections 1–4](SelectedEccentricity.md). Write $R^2=|S|$ at the chosen mark, temporarily using $R$ in place of $A$ in $w,Y,\Pi,\varepsilon$. At the start set $x=\psi=0$, $w=1$, $\phi=\phi_0$ with $\phi_0=0$ or $P/2$. There are two choices of the initial $y$, parametrized near $t=t_*$ by
$$
 \begin{array}{c|cc}
 & y & \text{major amplitude }M_*\text{ of the limiting }\Pi\\ \hline
 H &-\sqrt c\,t&1\\
 L &-\sqrt c/t&1/t
 \end{array}
$$
These exhaust the possible limits of marked data by selection. In the oscillator $x=0$ at precisely the two types of axes, the sign of $y$ being negative for positive turn. The scales are comparable since $\min |S|/A^2\ge\delta$.

Let $J=mP/2$ and use the free parameter $H_{\rm time}=J/R^2$. In the limiting motion the desired endpoint after $n$ quarter turns is reached when
$$
 H_{\rm time}=\frac{n\pi M_*^2(1+t^2)}{4\omega}.
$$
At that point $x=0$ transversely, since $t<1$, and the stress angle is $n\pi/2$. The averaging argument at fixed phase increment $J$, including convergence of first derivatives with respect to the initial variables and $H_{\rm time}$, applies to either phase origin. Thus the actual endpoint equation $x_{\rm end}=0$ has a unique nearby solution $H_{\rm time}=H_m(t)$ with convergence in $C^1$ on a fixed interval about $t_*$. This uses the implicit function theorem with the limiting derivative bounded away from zero.

The corrected complex quantity $\mathcal C$ of (5) in [selection](SelectedEccentricity.md) is real at the start. At the endpoint it is $e^{2i\psi_{\rm end}}$ times a real scalar bounded away from zero, by its reflection identity (6). Along the graph $H_m(t)$ its imaginary change satisfies
$$
 \frac{\operatorname{Im}(\mathcal C_{\rm end}-\mathcal C_{\rm start})}
      {\varepsilon^2}
 \ \longrightarrow\
 \begin{cases}+1&H\\-1&L\end{cases}
 \ \cdot\ \frac{n\pi a_0}{2\omega M_*^2t}\,\mathscr Q(a_0^2),
 \qquad a_0=\frac{\sqrt c(1-t^2)}{2t}.                                \tag{4}
$$
The convergence is in $C^1$. Indeed the integral in formula (9) there has equal imaginary parts on the first and second quarters by reflection, and repeats every half turn. Starting at the low axis instead rotates the axes by a quarter turn to set $\psi=0$, multiplying the complex drift by $-1$. A different fast phase origin does not change the mean. This proves (4) for all fixed $n$.

The right side has a simple zero at $t_*$. It follows that for each marking and all sufficiently large $m$ there is exactly one nearby root of the actual equation. At this root $\psi_{\rm end}=n\pi/2$ exactly by the limiting angle and the nonzero real scalar. Reflection now gives a support return with increments $mP,n\pi$. Close after one or two such intervals as in (2). The resulting curve is a smooth analytic immersion by uniqueness of the reflected solutions. It cannot be a multiple cover since the geometric turning and phase counts $N,M$ are coprime. Its stress ratio tends to $t_*^2$, as required.

Conversely a sequence of marked elliptic-limit solutions has one of the stated initial limits and the specified limiting time, since the lifted angle covers exactly $n$ quarter turns between the marks. Hence uniqueness includes every such marked solution for $A$ sufficiently large, by contradiction along sequences. The two limiting types, and the sign of the curvature in the positive orientation, are well defined under the allowed equivalences. In particular a plane reflection requires reversing the parameter to restore positive turning, preserving this sign.

Passing to the opposite mark flips $H,L$ exactly when $n$ is odd, and flips the sign exactly when $m$ is odd. At least one flip occurs by coprimality. This pairs the four markings without fixed points, leaving two inequivalent elliptic shapes. Adding the unique short-family shape proves the theorem.

The [primitive period theorem](../PrimitivePeriods/README.zh.md) and the [count of mirror-symmetric similarity classes](../ThreeShapes/README.zh.md) have Lean proofs under the fixed positive relative-stress floor. The proof works directly with the reduced state and recovers the support period from one return. The stress-gap extension and the claims in the later sections require separate arguments.
