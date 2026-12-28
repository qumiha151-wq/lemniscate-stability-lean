# A common disk at arbitrary nonzero turning via a width estimate

Let $X$ be a smooth free elastic flow of closed immersed plane curves. Orient the curve to have positive turning number $n$ and put
$$
  U=L\int k^2\,ds,\qquad d=U-(2\pi n)^2,\qquad
  C=\frac{\int X k\,ds}{2\pi n},\qquad R=\frac{2\pi n}{\int k^2\,ds}.
$$
Equivalently, $n$ below is the absolute turning number, and the center uses the signed total turn in the denominator. There is a common disk in the convex hulls of all time slices, in particular no migration, in each of the following ranges.

| Turning number | Sufficient initial excess |
| --- | --- |
| $n=1$ | $d(0)\le 12$ by the [one-turn argument](TurnCenterProjection.md) |
| $n\ge 2$ | $d(0)\le4n$ |
| $n\ge81$ | $d(0)\le 8\pi+12\sqrt{1+16n^2}$ |

The last two rows follow from the same analytic criterion. Put $x=\sqrt d/(2\pi)$, $t=x/n$, $a=nt^2$ on each slice. A subscript zero denotes initial values. Assume $d(0)\le 8\pi+12\sqrt{1+16n^2}$ and
$$
 t_0\le0.23,\qquad a_0\le1.25,\qquad
 (1.65+\tfrac\pi2 a_0)t_0+t_0^2\le0.48.                               \tag{1}
$$
These hold in row two since $a_0\le1/\pi^2<0.104$, $t_0\le1/(\pi\sqrt2)<0.23$. In row three $a_0\le1.25$ by $\sqrt{1+16n^2}\le4.01n$, and $t_0\le1/8$. Now set $\beta=1.15t_0$. For any times $0\le s\le s'$,
$$
   \overline B(C(s),\beta R(s)+R(s')/100)
        \subseteq\operatorname{conv} X(s').
$$
The threshold $81$ just simplifies the scalar inequalities. No optimality is assumed.

## Support in a fixed direction

The [signed-turn estimates](../../../LengthGrowth/Research/NashSharp/NashSharp.md) ensure that $d$ is nonincreasing. Fix a time, scale length to $2\pi$, denote the rescaled position by $Y$, and let $z$ be its arclength. Use mean integration $\langle\cdot\rangle$ over a period. Write $K=n+u$ for rescaled curvature, so $\langle u^2\rangle=x^2$. Let $T,N$ be the unit tangent and left normal. Differentiation gives $(nY+N)'=-uT$. For an arc of length $l$ between any two points, use $\int uT=0$ over the full curve and pair $uT$ with the centered indicator of the arc. Cauchy–Schwarz gives
$$
        \left|\int_{\rm arc} uT\right|\le x\sqrt{l(2\pi-l)}\le\pi x .
$$
Thus any directional width $W$ of $Y$ satisfies $nW\le 2+\pi x$.

For a unit vector $e$ write $p=T\cdot e$, $v=N\cdot e$, $r=\max(Y\cdot e)-Y\cdot e$. We have $r'=-p$, $p'=Kv$, $v'=-Kp$. The derivatives of $rp$ and $pv$ give
$$
    \langle rKv\rangle=\langle p^2\rangle,\qquad
    \langle K(2p^2-1)\rangle=0,\qquad
    \langle p^2\rangle\ge(1-t)/2.
$$
The last step uses $|2p^2-1|\le1$ and $\langle |u|\rangle\le x$. Since $n+u\ge-u^2/(4n)$, the possibly negative contribution is bounded without counting inflections,
$$
 \begin{aligned}
 n\big(\max(Y\cdot e)-\langle KY\rangle\cdot e/n\big)
 &=\langle rK\rangle=\langle p^2\rangle+\langle rK(1-v)\rangle\\
 &\ge(1-t)/2-Wx^2/(2n)\\
 &\ge(1-t_0)/2-t_0^2-\tfrac\pi2 a_0 t_0\ \ge\ \beta+0.02 .
 \end{aligned}
$$
In physical units the scale factor is $L/(2\pi n)=(1+t^2)R$. Thus the support about $C$ is at least $(\beta+0.02)R$.

## Motion of the signed center

Write $F_*=K_{zz}+K^3/2$, $f=F_*/n^3$, $g=4-K/n$, $h=(u/n)v$ and $Q=\langle u_z^2\rangle/n^4$. For $x>0$ put $Z=\langle u^4\rangle/(n x^4)$. The [periodic sign inequality](../../../LengthGrowth/Research/NashDeficit/NashDeficit.md) gives $3Z^2 t^2\le4\pi^2 Q$. Therefore
$$
 \begin{aligned}
 \langle gf\rangle
 &=\tfrac32+3t^2+Q-\tfrac12 a Zt^2\\
 &\ge\tfrac32+(3-\pi^2 a^2/12)t^2\ \ge\ \tfrac32(1+t^2).
 \end{aligned}
$$
Here the first inequality completes the square in $Z$ and the last uses $\pi^2 a^2\le18$. The result at $x=0$ is immediate. We have $\|g\|_2^2=9+t^2$, $\|h\|_2\le t$, $|\langle gh\rangle|\le t^2$ by $\langle uN\rangle=0$. The curvature center and inverse energy variation from [the one-turn proof](TurnCenterProjection.md) now give
$$
 \frac{|C'\cdot e|}{R'}=
 (1+t^2)^2\frac{|\langle hf\rangle|}{\langle f^2\rangle}
 \ \le\ \frac{(1+t^2)(3.01+t)}3 t\le1.15t\le\beta .
$$
The middle inequality uses the Hilbert space reflection estimate there. Integrating the speed and using the support at $s'$ proves the disk inclusion.

[Lean constants and signed gap](../../Migration/TurnWidthBounds.lean) · [Lean support, speed and disk](../../Migration/TurnWidthDisk.lean) · [Audit](TurnWidthDiskVerification.json)

The Lean statements check the two explicit parameter ranges against (1), the negative-curvature inequality, the fourth-moment square completion, the support estimate from the width and tangent inputs, the reflected force bound and the final geometric inclusion. The later [many-turn theorem](../../TurnCenter/Research/ManyTurnDisk/README.zh.md) proves these inputs for the actual flow and establishes both parameter ranges.
