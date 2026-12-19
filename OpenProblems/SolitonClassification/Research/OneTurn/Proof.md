# Nonzero turning up to the double circle

[The physical statements in Lean](../../SolitonClassification/OneTurn/DoubleCircle.lean) · [中文导读](README.zh.md)

Let $k$ denote signed curvature in arclength, $F=k''+k^3/2$ and $U=\ell\int k^2$ on a smooth closed immersed plane curve of length $\ell$. All integrals use one full traversal, with multiplicity.

**Theorem.** Suppose $U\le16\pi^2$, the turning number is nonzero and $k$ is nonconstant. Then

$$
\left(\int k^2\right)\left(\int kF\right)<2\ell\int F^2 .
$$

In particular the only nonzero-turn similarities in this closed sublevel are the once and twice covered circles. Indeed, for a similarity with arbitrary rotation, translation and dilation rate $a$, the [balance identities](../../SolitonClassification/Turning/Balance.lean) give $\int kF=a\ell$ and $\int F^2=(a/2)\int k^2$.

By Cauchy–Schwarz the turning number has absolute value at most two. Equality already forces constant curvature and two traversals. Reflect to reduce the other case to turning number one. The [earlier one-turn estimate](../../SolitonClassification/Minimum/Physical.lean) proves strictness through $4\pi^2+74>36\pi$. On the remaining band $36\pi\le U\le16\pi^2$ we will prove a [uniform strengthening](../../SolitonClassification/OneTurn/Uniform.lean) for either sign of one turn. Define

$
\mathcal D=\ell^4\left(2\ell\int F^2-\int k^2\int kF\right).
$

Then $\mathcal D>U^3/4000$. In particular $\mathcal D/2>(2\pi)^4(U-4\pi^2)/1000$ since $8P^2(U-P)\le U^3$ for $P=4\pi^2$ and $U\ge2P$. This follows by factoring the difference as $(U-2P)(U^2+2PU-4P^2)$.

## 1. Keep the sign opposite to the total turn

Rescale to length $2\pi$. Brackets denote integration divided by $2\pi$, including on subintervals. Write $\theta'=k$, with $\theta(s+2\pi)=\theta(s)+2\pi$. Closure gives $\langle e^{i\theta}\rangle=0$. Put

$$
t^2=\langle k^2\rangle,\quad u=1/t,\quad
G=4F-t^2k,\qquad t>0 .
$$

The energy range gives $1/2\le u\le0.592$. Suppose $4000\mathcal D\le U^3$. Since $U=(2\pi)^2t^2$ and $\mathcal D=2(2\pi)^6(\langle F^2\rangle-t^2\langle kF\rangle/2)$, expansion gives $\langle G^2\rangle\le1.002\,t^6$. Hence for every continuous test $w$ and real $s$,

$$
2s\langle Gw\rangle\le 1.002s^2t^4+t^2\langle w^2\rangle . \tag{1}
$$

Set $v=(-k)_+$, $h=k_+$, and define

$$
D=\langle v\rangle=zt,\qquad y=\langle v^2\rangle=Yt^2,
\qquad q=\langle v k''\rangle=Qt^4 .
$$

Start a period where $k\ge0$. A reversed arc is a closed subinterval with $k\le0$ and zero endpoint curvatures. Interior zeros are allowed. Let $d$ be the largest mass $\langle v\rangle_B$ of such an arc, or zero if there is none. Compactness of the endpoint pairs gives a maximum since the sign condition is equivalent to $\langle h\rangle_B=0$ for nondegenerate intervals. Then $z\ge du$, and $u+2z\le1$ follows from $1+2D=\langle |k|\rangle\le t$. In particular $d\le1/2$.

## 2. One excursion estimate and a gluing argument

On a reversed arc $B$ put $m=\langle v\rangle_B$, $y_B=\langle v^2\rangle_B$ and $q_B=\langle vk''\rangle_B=\langle (k')^2\rangle_B$. If $v$ reaches $M$, split there and integrate a primitive of a continuous nonnegative $\psi$ on each side. Cauchy–Schwarz gives

$$
\left(\frac1\pi\int_0^M\psi(x)\,dx\right)^2
\le q_B\langle\psi(v)^2\rangle_B. \tag{2}
$$

Take $M$ to be the maximum. For $\psi(x)=\sqrt{x(M^3-x^3)}$ the integral equals $\pi M^3/6$ by setting $x=r^2$ and then $p=r^3$. For $\psi(x)=\sqrt{x(M-x)}$ it equals $\pi M^2/8$. Thus

$$
M^6/36\le q_B(M^3m-\langle v^4\rangle_B),
\qquad M^4/64\le q_B(Mm-y_B).
$$

Completing the first square gives $\langle v^4\rangle_B\le 9m^2 q_B$. The second gives $4y_B^3\le27m^4 q_B$ by $256b^3(a-b)\le27a^4$ for $a,b\ge0$, with $a=Mm,\ b=y_B$. If a denominator vanishes the claims follow from $v=0$ on the arc. For $X\ge0$, take the tangent to the cubic **on the arc**, obtaining $4(3X^2y_B-2X^3m)\le27d^2q_B$.

We now have inequalities between integrals of continuous functions, each with zero integrand off the reversed region. They pass to the whole period. Indeed, suppose $\int_B f\ge0$ on each reversed arc and $f\ge0$ where $k\ge0$. Maximize a primitive of $f+\varepsilon$ on the compact set where $k\ge0$. A maximizing point before the right endpoint would be followed by a gap in this set, since the primitive increases locally. The next point in the set has strictly larger primitive by the arc inequality, a contradiction. Let $\varepsilon\downarrow0$. This also proves $0\le q_B\le q$ by applying the same argument outside $B$.

With $X=tx$ we obtain, for every $x\ge0$,

$$
\langle v^4\rangle\le9d^2q,\qquad
4(3x^2Y-2x^3z)\le27d^2Q. \tag{3}
$$

## 3. What closure costs

For $d>0$, choose a maximal arc, let $\theta_0$ be the midpoint of its endpoint angles in the real lift, and write

$$
W(\phi)=\sqrt{1+0.9\cos\phi},\quad w=W(\theta-\theta_0),\quad
I=\langle W\rangle,\quad j(d)=\frac1{2\pi}\int_{-\pi d}^{\pi d} W(\phi)\,d\phi .
$$

Then $\langle w^2\rangle=1$ by closure, $\langle kw\rangle=I$ by the total turn and $\langle vw\rangle\ge j(d)+0.316(D-d)$ by integration on the chosen arc. We use the elementary bounds

$$
I\ge0.9316,\qquad j(d)\ge1.378d-0.538d^3 .
$$

For the first, interpolate $\sqrt{1+0.9x}$ as a polynomial of degree six at the values of $x$ corresponding to square roots $5/16,5/8,9/8,11/8$, with double contact at the last three. The error is nonnegative on $[-1,1]$ by the positive seventh derivative and the location of the first node. The [exact factorization and periodic primitive](../../SolitonClassification/OneTurn/Weight.lean) give the mean of the minorant as $99955242222670699889625/107275972091904000000000$. For the second, $\cos\phi\ge2(1-\phi^2/8)^2-1$ gives $W(\phi)\ge1.378-0.1635\phi^2$ on $[-\pi/2,\pi/2]$.

Cauchy–Schwarz gives $2\ge t\ge\langle |k|w\rangle=I+2\langle vw\rangle$. Since $0.9316+2j(0.416)>2$, we have

$$
d<0.416,\quad R=4-18d^2>0,\qquad
\langle vw\rangle\ge1.062d-0.538d^3+0.316D .
$$

Also $w\ge1.09$ on the chosen arc. The conclusions about $d$ and $R$ hold trivially when $d=0$.

## 4. Force and the cost of changing sign

Equation (3) gives $\langle Gv\rangle\ge Rq+t^2y$. Test (1) first with $v$ and $s=1/2$, then with $t+Lv$ and arbitrary $s>0$. The first test gives $Rq\le1.002t^4/4\le4.008$. For the second use

$$
\langle h^3\rangle\ge 2rt(t^2-y)-r^2t^2(1+D),\quad
2t\langle v^3\rangle\le\alpha q+(9d^2/\alpha)t^2 y.
$$

The first follows by integrating $h(h-rt)^2$. The second follows by Cauchy–Schwarz and (3). With $L\ge0,\ \alpha>0$ the result is

$$
4r(1-Y)-2r^2(u+z)-u+(L-9d^2/\alpha)Y+(LR-\alpha)Q
\le\frac{1+2Lz+L^2Y+1.002s^2}{2s}. \tag{4}
$$

Use $P$ for the coefficient called *U* in the Lean test parameters. For the small-mass regime, integrate $(t-ch-Pv)^2\ge0$ to get

$$
(P^2-c^2)Y\ge 2cu+2(P+c)z-1-c^2. \tag{5}
$$

For larger masses, let $H>0$ satisfy $H(1-(1+d)^2/4)<d$. The chosen arc reaches height $H$ because its relative length is at most $1-(1+D)^2/4$, by Cauchy–Schwarz on $h$ off the arc. Suppose $P>1$ and $PH\le1.09c$. Apply (2) with $\psi(x)=(1.09c-Px)_+$ up to a peak. On the arc, $\psi(v)\le |h+Pv-cw|$. Using $Rq\le4.008$ and $4.008(2\pi)^2<159$ gives

$$
\langle(h+Pv-cw)^2\rangle\ge S=\frac{(2c\cdot1.09H-PH^2)^2 R}{159}.
$$

Expanding the square and using Section 3 gives $1+(P^2-1)Y\ge au^2+buz$ with

$$
a=2c(0.9316+(1+P)(1.062d-0.538d^3))-c^2+S,\quad b=2c(1+P)0.316.
$$

Subtract $a(u-1/2)^2+b(u-1/2)(z-d/2)\ge0$ to get

$$
(P^2-1)Y\ge(a+bd/2)u+bz/2-(a+bd)/4-1. \tag{6}
$$

## 5. Closing the inequalities

All decimals below are rational numbers. In the first row increase $d$ to $0.355$ in (3) and (4) only, weakening both inequalities. In the other rows retain $d$.

| Mass range | $L$ | $\alpha$ | $r$ | $s$ | $x$ | $P$ | $c$ | $H$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $[0,.355]$ | 2.33 | 1.28 | 1.07 | 1.66 | .763 | 1.307 | .936 | — |
| $[.355,.378]$ | 3.89 | 1.28 | 1.08 | 2.43 | .838 | 1.535 | 2.26 | .62 |
| $[.378,.394]$ | 4.67 | 1.26 | 1.09 | 2.77 | .925 | 1.451 | 2.224 | .62 |
| $[.394,.405]$ | 4.98 | 1.21 | 1.12 | 2.89 | 1.018 | 1.363 | 2.19 | .70 |
| $[.405,.416]$ | 7.44 | 1.19 | 1.11 | 4.01 | 1.073 | 1.283 | 2.15 | .70 |

Multiply the left side minus the right side of (4) by the squared mass parameter used in that row. Replace the $Q$ term using (3), then replace $Y$ using (5) or (6). Both coefficients have the required nonnegative signs. The resulting affine function of $(u,z)$ must be nonpositive. Yet in row one it is strictly positive under $1/2\le u\le0.592,\ 0\le z\le(1-u)/2$. In each later row it is strictly positive at the three vertices

$$
(1/2,1/4),\qquad(1/2,d/2),\qquad (1,d)/(1+2d)
$$

of the triangle $u\ge1/2,\ du\le z\le(1-u)/2$. This is a contradiction. The [affine reduction](../../SolitonClassification/OneTurn/Triangle.lean) and [exact interval checks](../../SolitonClassification/OneTurn/Cells.lean) include all endpoints. After clearing the final positive denominator each check on $[l,h]$ uses only nonnegative powers of $d-l$ and their products with $h-d$, up to total degree eight.

The [third-level theorem](../../SolitonClassification/OneTurn/DoubleCircle.lean) therefore reduces the question of a third value below $16\pi^2$ to the zero-turn sector. No conclusion on existence of such a zero-turn profile follows from this test.
