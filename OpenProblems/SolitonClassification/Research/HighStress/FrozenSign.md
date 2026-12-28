# Analytic sign of the transverse limit on the unstable branch

Consider the positive unstable orbit of Sections 2–3 of
[RotatingRadialWave.md](RotatingRadialWave.md). Our only assumptions at the negative end are that the lifted angle, curvature and its derivative tend to zero, with the angle and curvature eventually positive. We use the differential bounds in (10) there at large amplitude. Write
$$
 T=(g,f)=(\cos\theta,\sin\theta),\qquad
 \theta'=K,\qquad K'=V,\qquad V'=f-K^3/2 ,
$$
where a prime denotes the derivative in frozen arclength $x$ and
$\theta\to0$ at the negative end. Put
$$
 e=K^2/2,\qquad h=Vf-eg,\qquad B=-ef-Vg,\qquad
 A=(h^2+B^2)^{1/2}=(e^2+V^2)^{1/2}.
$$
Thus $A=A_f$ and $B=B_f$ in the notation of that paper.

**Theorem.** On this branch $h\to+\infty$ and
$$
       C_{\rm f}=\lim_{x\to+\infty} B/\sqrt A
               \quad\text{exists and satisfies}\quad C_{\rm f}\le-1/100.
$$
The proof uses no numerical integration. The optional numerical enclosure in the construction gives more digits.

## 1. The first crossing of the opposite tangent

Direct differentiation gives
$$
 h'=f^2,\qquad B'=-fg,\qquad e=-hg-Bf.
$$
In particular $h>0$ at every finite time since it tends to zero at the
negative end and $f$ is positive sufficiently far to the left. Also the
derivative of $(h,B)$ has norm at most one. Hence $K,V$ stay bounded
on finite forward intervals and the solution continues globally.

Consider any interval $(-\infty,x]$ throughout which $K>0$ and $0<\theta\le\pi$. Such intervals exist by the assumptions at the negative end. On this half-turn we prove
$$
 U_0(\theta):=\frac43\big(\cos(\theta/2)-\cos\theta\big)
           \le e\le 1-\cos\theta=:U_1(\theta) .                       \tag{1}
$$
First put $W=K+\theta-V$. The exact equation
$$
 W'+W=2K+\theta-\sin\theta+K^3/2\ge0
$$
implies $W\ge0$ by differentiating $e^x W$ and taking the limit at the negative end. Now $Z=2\theta-K$ satisfies $Z'+Z=W+\theta\ge0$, hence $K\le2\theta$. Since $\sin(\theta/2)\ge\theta/\pi$, this gives $e\le\pi^2 U_1$.

The improvement of this coarse constant is the key step. For any $C\ge1$,
$$
 e\le C U_1\ \text{on the interval}
       \quad\Longrightarrow\quad e\le\sqrt C\,U_1\ \text{there}.        \tag{2}
$$
Indeed in the angle variable $e_\theta=V$ and $e_{\theta\theta}+e=f/K$. The two comparison functions $U_0,U_1$ have right sides $\cos(\theta/2),1$ and both start with zero value and derivative, as does $e$. Nonnegative forcing implies a nonnegative solution in this comparison on a half-turn. Equivalently, stay in arclength. For $a'=K v$, $v'=r-Ka$, and $a,v\to0$ on the negative end, the derivative of
$$
 a(t)\cos(\theta(x)-\theta(t))+v(t)\sin(\theta(x)-\theta(t))
$$
is $r(t)\sin(\theta(x)-\theta(t))$. If $r\ge0$, this proves $a(x)\ge0$ directly. This identity also avoids dividing by a quantity tending to zero.

Set $d=\sqrt C$. From the assumed upper bound we get $K\cos(\theta/2)\le d f$. Apply the comparison to $a=d e-U_0$ to obtain $U_0\le d e$. With $u=\cos(\theta/2)$ we have
$$
 U_0-\sin^2\theta/2=\tfrac23(1-u)^2(3u^2+6u+2)\ge0.
$$
Thus $f\le dK$, since $d\ge1$. The comparison applied to $a=d U_1-e$ proves (2). The set of admissible constants is closed and nonempty. Its least element can be no greater than its own square root, so it is one. The lower comparison at $C=1$ proves (1).

The lower bound in (1) is positive and bounded away from zero after any fixed small positive angle up to $\pi$. Hence the interval can end only at a point $x_\pi$ with $\theta(x_\pi)=\pi$, and it must do so in finite time since $\theta'=K$.

For $u=\cos(t/2)$, (1) implies
$$
 u\le\frac{\sin t}{K(t)}
    \le\sqrt{\frac32}\,u\sqrt{\frac{1+u}{1+2u}}
    \le\sqrt{\frac32}\,u .
$$
Since $h_\theta=\sin^2\theta/K$ and $B_\theta=-\cos\theta\sin\theta/K$,
integration gives
$$
 \begin{aligned}
  &\frac43\le h(x_\pi)\le\sqrt{8/3},\\
  &B(x_\pi)\le -\frac{2\sqrt2}{3}
       +\sqrt{\frac32}\left(\frac{2\sqrt2}{3}-\frac23\right)<-0.60 .
 \end{aligned}                                                       \tag{3}
$$
For the second line split the integral at $\pi/2$, using the lower
bound on the first half and the upper bound on the second.

## 2. A corrected quantity with a one-sided drift estimate

The following identities hold at every subsequent time, including all
later zeros of $K$. Introduce
$$
 \begin{aligned}
 D(f)&=2f^3-f-1/3,\qquad P=Kf-\tfrac32 B^2,\\
 L&=B+\frac{Kg}{3h}+\frac{D(f)}{9h^2},\qquad
 q=-\frac L{\sqrt h}\exp\!\left(-\frac{P}{6h^2}\right).
 \end{aligned}                                                       \tag{4}
$$
Here $P$ is an auxiliary scalar. The product derivatives
$$
 (Kg)'=-B-3ef,\qquad (Kf)'=h+3eg,\qquad f'=Kg
$$
and $e=-hg-Bf$ give
$$
 \begin{aligned}
 P'&=h(3f^2-2),\\
 L'&=(f^2-1/3)L/h-\frac{(3f^2-1/3)D(f)}{9h^3},\\
 q'&=\frac{P f^2}{3h^3}q+
      \exp\!\left(-\frac{P}{6h^2}\right)
                      \frac{(3f^2-1/3)D(f)}{9h^{7/2}} .              \tag{5}
 \end{aligned}
$$
The constant in $D(f)$ makes the last numerator nonnegative when
$|f|\le1/3$, since $2f^3-f\le |f|$. For $|f|\le1$ one has
$|2f^3-f|\le1$. Consequently for all $|f|\le1$
$$
 |D(f)|\le4/3,\qquad
 \frac{(3f^2-1/3)D(f)}9\ge-\frac{32}{81}f^2\ge-0.4 f^2.                \tag{6}
$$
For the second estimate outside the small interval use
$0\le3f^2-1/3\le(8/3)f^2$.

We next bound the factors of (5) whenever $0\le q\le1/2$. Throughout
this calculation $h\ge4/3$. Write $y=|B|/\sqrt h$. Since $e\le A$,
$$
 |K|\le\sqrt{2h}(1+B^2/h^2)^{1/4}
       \le\sqrt{2h}\,(1+B^2/(4h^2)).
$$
Thus $P\le\sqrt{2h}$ and $P/(6h^2)<0.16$.
The inequality $\exp(t)\ge1+t$ gives
$\exp(P/(6h^2))\le1/(1-0.16)<1.2$. Hence $|L|/\sqrt h\le0.6$ and
$$
 y\le0.6+\frac{\sqrt2}{4}(1+3y^2/4)^{1/4}
                      +\frac4{27h^{5/2}}<0.673+0.354(1+3y^2/4)^{1/4}.
$$
If $y\ge1.1$, the fourth root is at most $1.18\,y/1.1$, by
raising both sides to the fourth power and checking at $1.1$.
This would imply $1.1<0.673+0.354\cdot1.18$, impossible. Therefore
$$
 |K|/h\le\sqrt{3/2}\cdot1.18<1.45,\qquad
 P/h\ge-1.45-\tfrac32(1.1)^2>-3.3 .
$$
In particular $-P/(6h^2)\le0.4125$, so the exponential in (5) is
bounded above by $(1-0.4125/2)^{-2}<1.6$, again by
$\exp(t)\ge1+t$. Combining (5) and (6) proves
$$
       q'\ \ge-\left(1.1 q+\frac{0.64}{h^{3/2}}\right)
                                 \frac{h'}{h^2}\qquad (0\le q\le1/2).
                                                                         \tag{7}
$$

## 3. A barrier through all subsequent oscillations

At $x_\pi$ we have $f=0,\ g=-1,\ K=\sqrt{2h},\ P\le0$. By (3)–(4)
$$
              q\ \ge\ \frac{0.60}{\sqrt h}+\frac{\sqrt2}{3h}>1/2 .
$$
Put $z=0.1+0.8/h,\ w=z^2$. Then $0.1<z\le0.7$ and $w\le0.49$.
Wherever $0\le q\le w$, the estimate
$$
 1.1z^2+\frac{0.64}{h^{3/2}}
    \le \left(1.1z+\frac{0.8}{\sqrt h}\right)z\le1.6z
$$
and (7) give $q'\ge -1.6 z h'/h^2=w'$. Thus $q\ge w$ on the
whole forward half-line. Indeed on any excursion through $0<q<w$
beginning at equality, the difference $q-w$ is nondecreasing. Such
an excursion is impossible, and a zero of $q$ would require one.
This argument allows $h'=0$ at isolated points or on intervals.

## 4. Passage to the limit

We verify escape directly from $P'=3hh'-2h$. If $h$ were bounded on
the positive end, integration from $x_\pi$ and $h\ge4/3$ would give
$P(x)\le O(1)-(8/3)x$. But $|B'|^2\le h'$, so for $x>t>x_\pi$
$$
 |B(x)|\le |B(t)|+\sqrt{(x-t)(h(x)-h(t))}.
$$
Dividing by $\sqrt x$, then taking $x\to\infty$ and $t\to\infty$ in
that order gives $B(x)=o(\sqrt x)$. Thus $|K|\le\sqrt{2A}=o(x^{1/4})$
and $P=o(x)$, a contradiction. Hence $h\to\infty$.

After $h>11$, the bounds (10) in
[RotatingRadialWave.md](RotatingRadialWave.md) give
$|\widehat h-h|\le0.143,\ \widehat h'\ge0.28$ and
$|J_f'|\le0.77/A^2$ with $|I-J_f|\le0.472/A$ for $I=B/\sqrt A$.
Since $A\ge h$ grows at least linearly, $J_f'$ is integrable and
$I$ has a finite limit $C_{\rm f}$. Now $B=O(\sqrt A)$ and
$A^2=h^2+B^2$ imply $h/A\to1$. Thus $K=O(\sqrt h)$,
$P=O(h)$ and the two added terms in $L$ are $O(h^{-1/2})$.
Consequently $q\to-C_{\rm f}$. The barrier proves the theorem.

For the closing argument of [RotatingRadialWave.md](RotatingRadialWave.md),
one can use the finite positive number $-C_{\rm f}$ in choosing the
two faces directly. It suffices to require
$B_-\,\mathcal M(\tau_+)<-C_{\rm f}<B_+\,\mathcal M(\tau_-)$.
In particular the existence, sign and asymptotic formulas for the
rotating examples do not depend on the narrower enclosure.

## 5. Verification

[IncomingSign](../../SolitonClassification/IncomingSign.lean) proves the whole theorem above for any [incoming orbit](../../SolitonClassification/FrozenIncoming.lean). Its hypotheses comprise the polynomial system, a compatible lifted angle and the qualitative behavior on the negative end. The [initial estimate](../../SolitonClassification/FrozenCoarse.lean), [two comparisons](../../SolitonClassification/FrozenSandwich.lean) and [half-angle bounds](../../SolitonClassification/FrozenRatios.lean) give (1) by optimizing the constant. The [finite crossing](../../SolitonClassification/FrozenExit.lean) and [section bounds](../../SolitonClassification/FrozenEndpoints.lean) give $4/3\le h\le1.64$ and $B\le-0.6$, rounding the upper comparison factor to $1.225$. [Audit record](IncomingSignVerification.json).

The intermediate theorem [negative_scattering](../../SolitonClassification/FrozenSign.lean) takes a solution of the frozen differential equations on the real line. At a single time it assumes
$$
       f=0,\qquad g=-1,\qquad K\ge0,\qquad
       4/3\le h\le1.64,\qquad B\le-0.6 .
$$
It proves existence of the limit, its bound $C_{\rm f}\le-1/100$, divergence of $h$ and $A$, and convergence of the stress direction. No input at a later time is needed. The [geometric existence theorem](../RotatingExpanders/README.zh.md) uses the [four-parameter shooting proof](RotatingRadialWave.md#7-a-formal-proof-with-four-shooting-parameters). The [incoming sign theorem](../../SolitonClassification/IncomingSign.lean) starts from qualitative data at negative infinity.

The [cancellations](../../SolitonClassification/FrozenCancellation.lean) are differentiated on the actual polynomial system. The [strip estimate](../../SolitonClassification/FrozenStrip.lean) uses $K^2\le2h+3B^2/4$ for $h\ge4/3$, obtained by squaring, to avoid taking fourth roots. Together with the [drift estimate](../../SolitonClassification/FrozenDrift.lean), [opposite tangent bound](../../SolitonClassification/FrozenOpposite.lean) and [scalar barrier](../../SolitonClassification/FrozenBarrier.lean) this proves persistence of the lower bound for $q$. The [escape proof](../../SolitonClassification/FrozenGrowth.lean) first reaches $h>11$ by contradiction using the increment inequality of Section 4. The [tail convergence](../../SolitonClassification/UnstableLimit.lean) and [change of variables](../../SolitonClassification/FrozenError.lean) then identify both limits.
