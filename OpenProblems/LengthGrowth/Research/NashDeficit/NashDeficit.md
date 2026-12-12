# A sign-moment inequality and an explicit basin for every nonzero turning number

For a smooth closed immersed plane curve let $L$ denote length, $k$ signed curvature, $U=L\int k^2\,ds$, and $n=(2\pi)^{-1}\int k\,ds$. Put
$$
             A(n)=8\pi+12\sqrt{1+16n^2}.
$$

**Theorem.** Suppose $|n|\ge1$ and $U(0)\le (2\pi n)^2+A(n)$. Along the free elastic flow the same bound is preserved, $U$ decreases strictly at every noncircular slice, and $L(t)=O((1+t)^{1/4})$. The strict slice inequality, preservation of the upper bound and the fourth-root conclusion are proved in Lean for the actual flow. [Geometric theorems](../../LengthGrowth/ActualFlow/NashDeficitTurn.lean) · [Kernel audit](NashDeficitVerification.json)

**Consequences.** The length-normalized curve converges smoothly up to reparametrization to the $|n|$-covered circle, and $L(t)/t^{1/4}\to 2^{1/4}2\pi |n|$. Any self-similar solution satisfying the same hypothesis is that circle up to similarities. These consequences use the written limit argument below.

The oscillation allowance grows like $48|n|$. At one turn it exceeds $74$, so this proof suffices for the nonzero-turn branch of the [two-shape theorem](../BernoulliBall/BernoulliBall.md). The argument uses no Fourier projection and needs no estimate of the tangent. Its main ingredient is a periodic scalar inequality.

## A deficit in the two-sign mass estimate

Let $u$ be a nonzero real $C^1$ periodic function with zero mean and period $L$. Integrals are over one period. Write
$$
 V=\int u^2,\quad Q=\int (u')^2,\quad I=\int u^4,\quad
 A=\int u_+^2,\quad B=\int u_-^2,\quad M=\int u_+=\int u_- .
$$
All are positive, $V=A+B$. Put $z=LI/V^2$, $q=L^2Q/V$. Then
$$
                     q\ge3z^2+4\pi z+3.                              \tag{1}
$$

First define $a=A/M$, $b=B/M$, and $g(y)=1-y_+/a-y_-/b$. Both levels $a,-b$ are attained since $\max u_+\ge a$ and $\max u_-\ge b$. The primitive of $g$ increases by $(a+b)/2$ from $-b$ to $a$. The two arcs joining these levels must each account for at least that much total variation. Thus
$$
 Q\big[L-M^2(1/A+1/B)\big]
 = Q\int g(u)^2\ge\left(\int |g(u)u'|\right)^2
 \ge(a+b)^2=V^2/M^2 .
$$
In particular $M^2V\le LAB$. Multiplication by $LAB$ gives
$$
                 LQ(LAB-M^2V)\ge V^3 .                                \tag{2}
$$
This is where the extra constant in (1) comes from. [Two arcs](../../LengthGrowth/ActualFlow/NashDeficitFlux.lean) · [Periodic reduction](../../LengthGrowth/ActualFlow/NashDeficitPeriodic.lean)

## Combining the moments

We recall the [two sign estimates](../../LengthGrowth/ActualFlow/NashPeriodicMoments.lean)
$$
          3I^2\le(A^3+B^3)Q,\qquad
          \tfrac{16\pi^2}{27}(A^3+B^3)\le M^4 Q .
$$
For either $v=u_\pm$ cut at a zero. Set $D=\int v^2$, $G(s)=\int_0^s v^2$, $H=\max v$. The first estimate follows from
$\int v^4=-2\int (G-D/2)vv'$ and $\int(G-D/2)^2v^2=D^3/12$, applying Cauchy first on the interval and then to the two signs. For the second,
$$
 \left(\int (v')^2\right)(HM-D)\ge
 \left(2\int_0^H\sqrt{y(H-y)}\,dy\right)^2=\pi^2H^4/16 .
$$
Here the two sides of a peak give the two crossings. Use $x^4\ge(256/27)(x-1)$ at $x=HM/D$ and sum over signs.

The estimates imply $4\pi I\le 3 M^2 Q$. Multiply the first estimate by $L^2$, the last inequality by $LV^2$, and (2) by $3V$. On addition,
$$
 3 L^2 I^2+4\pi L I V^2+3V^4\le L^2 V^3 Q ,
$$
because $V^3=A^3+B^3+3ABV$. Division by $V^4$ proves (1). [Lean combination](../../LengthGrowth/ActualFlow/NashDeficitCombination.lean)

## Testing the force

Use unit length for this slice and put $\mu=2\pi n$, $m=\mu^2$, $u=k-\mu$, $d=V=U-m$. If $d=0$, curvature is constant. Suppose $0<d\le A(n)$. We have $A(n)\le2m$ since $\sqrt{1+16n^2}\le(25/6)n^2$ for $|n|\ge1$.

Write $F=k''+k^3/2$. The identities $L'=\int kF$ and $(\int k^2)'=-2\int F^2$ show that a nonnegative rate for $U$ requires
$$
 \|F-(U/4)k\|_2\le (U/4)\sqrt U .
$$
Test against $4\mu-k$. Integration by parts and the centered moments give
$$
 \begin{aligned}
 Q-I/2+3md+\tfrac32 m^2
 &=\int (4\mu-k)F\\
 &\le\tfrac{m+d}4\left(3m-d+\sqrt{(m+d)(9m+d)}\right).
 \end{aligned}
$$
For $0\le t\le2$,
$$
 (1+t)\left(3-t+\sqrt{(1+t)(9+t)}\right)
              \le 6+\tfrac{178}{25}t .
$$
Indeed $(3+128t/25+t^2)^2-(1+t)^3(9+t)=t(1700+1384t-1100t^2)/625\ge0$. Use $t=d/m$ to obtain
$$
           2(q+\tfrac{61}{50}m)\le dz .
$$
Combine with (1), use $d\le A(n)$, and set $r=\sqrt{1+16n^2}$. We obtain
$$
            6(z-r)^2+\left(\tfrac{244}{25}\pi^2-96\right)n^2\le0 .
$$
This is impossible since $\pi>3.14$. This proof works for both signs of $n$. [Scalar allowance](../../LengthGrowth/ActualFlow/NashDeficitCap.lean) · [Force test](../../LengthGrowth/ActualFlow/NashSliceSign.lean)

## From a slice to a limit

The sign is invariant under fixed dilation. The signed turning is conserved, so the strict sign at the upper level keeps the trajectory in the sublevel set. Bounded $U$ gives the fourth-root length bound by the [growth equivalence](../../LengthGrowth/ActualFlow/GrowthEquivalence.lean).

For completeness, the smooth limit follows by the argument in Sections 4 and 5 of the [curvature-ball proof](../BernoulliBall/BernoulliBall.md). There the scaled period is $2\pi$. The bound on $U$ supplies a uniform curvature $L^2$ bound, and the normalized equation supplies bounds for all spatial derivatives. The rescaled time is infinite. Along some sequence the derivative of $U$ in this time tends to zero. Every smooth subsequential limit along that sequence has the same winding, and the strict sign forces constant curvature $n$. Consequently $U\to(2\pi n)^2$ by monotonicity. The squared distance of normalized curvature from $n$ equals $U/(4\pi^2)-n^2$, so smooth compactness gives convergence over the full trajectory. Mean position tends to zero and a parameter shift absorbs any angular phase. With $\lambda=L/(2\pi)$, the normalized length law gives $d(\lambda^4)/dt\to2n^4$, proving the stated coefficient.
