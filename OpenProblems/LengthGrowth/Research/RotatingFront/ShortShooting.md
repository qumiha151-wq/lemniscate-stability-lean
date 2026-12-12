# Two-column shooting for the rotating elastic profile

This gives an alternative proof of the existence statement in
[Part I, Section 1](RotatingFront.md). The finite calculation consists of
64 polynomial segments up to arclength 48. A single forward error estimate
controls a two-parameter family of solutions. The terminal equation is a
contraction in a square. The verification needs no inversion of a
numerically computed matrix.

Run `python -B short_shoot.py` with assertions enabled. The
[standalone checker](short_shoot.py) uses only integers and rational
numbers from the Python standard library. The local Taylor recurrences
generate trial polynomials. The proof uses their full residuals, recomputed
by exact convolution, so it needs no model of rounding errors in the
generator.

## 1. Shooting data and claim

Let $f$ be the five-dimensional field
$$
 (k,p,F,G,\omega)'=(p,F-k^3/2,kG+\omega,1/2-kF,0).
$$
Use the maximum norm and its induced operator norm unless otherwise
specified. Put $q=2^{128}$ and
$$
 \bar p=-809035527403023281106366189113116557190/q,\qquad
 \bar\omega=39144488583636033607224698318675318085/q.
$$
The initial data are $Y(0)+W(0)\xi$, where
$$
 Y(0)=(0,\bar p,0,0,\bar\omega),\qquad
 W(0)=2^{-40}\begin{pmatrix}
 0&0\\-33079&-1691909\\0&0\\0&0\\-1473659&-181365
 \end{pmatrix},\qquad |\xi|\le R=3\cdot10^{-8}.
$$
Only the slope and frequency vary. Their changes are below $10^{-13}$.
Define the affine offset from the circle and its linear part by
$$
 X(y)=(k-1,p,F-1/2,G+\omega),\qquad
 L v=(v_1,v_2,v_3,v_4+v_5).
$$
In particular $\|L\|=2$.

**Claim.** For some $\xi$ in this square the solution exists on the whole
line, with $k,F,G$ odd and $p$ even. On the positive end,
$$
             |X(y(s))|\le1.2\cdot10^{-5} e^{-(s-48)/5},
                        \qquad s\ge48.                              \tag{1}
$$
It has exactly three simple curvature zeros $-r,0,r$ with
$20/8<r<21/8$.

For any quantity $u$ defined on the shooting square use the two bounds
$$
 \sup_\xi |u_\xi|,\qquad
 [u]=\sup_{\xi\ne\xi'}\frac{|u_\xi-u_{\xi'}|}{|\xi-\xi'|/R}.
$$
Brackets always refer to this scaled Lipschitz seminorm.

## 2. A spectral bound with constant three

Write $x=X(y)$, $z=\omega-\bar\omega$. Then $x'=Ax+g(x,z)$ with
$$
 A=\begin{pmatrix}
 0&1&0&0\\ -3/2&0&1&0\\ -\bar\omega&0&0&1\\ -1/2&0&-1&0
 \end{pmatrix},
 \qquad g=(0,-3x_1^2/2-x_1^3/2,x_1(x_4-z),-x_1x_3).
$$
The characteristic polynomial is
$P(\lambda)=\lambda^4+5\lambda^2/2+\bar\omega\lambda+2$.
Choose $a$ by
$$
 16a^2((5/4+2a^2)^2-2)=\bar\omega^2,\qquad .2895<a<.2896 .
$$
Substitution at the two rational endpoints and monotonicity on this
interval prove existence and uniqueness. Factoring into
$(\lambda^2+2a\lambda+a^2+b^2)(\lambda^2-2a\lambda+a^2+c^2)$ gives
$$
 b^2=5/4+a^2-\bar\omega/(4a),\qquad
 c^2=5/4+a^2+\bar\omega/(4a).
$$
Thus $1.111<b<1.112$ and $1.197<c<1.198$. Denote by $P_s,P_u$ the
projections for the pairs $-a\pm ib$ and $a\pm ic$.

For each eigenvalue use the right column and left row
$$
 V=(1,\lambda,\lambda^2+3/2,\lambda^3+3\lambda/2+\bar\omega)^t,\qquad
 J=(\lambda^3+\lambda,\lambda^2+1,\lambda,1).
$$
Multiplication gives $JV=P'(\lambda)$, so the individual projection is
$VJ/P'(\lambda)$. The following bounds follow from the rational intervals
above.

| pair | $\lvert\lambda\rvert$ | $\lvert\operatorname{Re}(\lambda^2)\rvert$ | $\lvert\operatorname{Im}(\lambda^2)\rvert$ | $\lvert P'(\lambda)\rvert$ |
|---|---|---|---|---|
| stable | $(1.148,1.15)$ | $(1.150,1.153)$ | $<.645$ | $>3.05$ |
| unstable | $(1.231,1.233)$ | $(1.348,1.352)$ | $<.694$ | $>3.29$ |

For the last column, the two distances to the opposite pair are at least
$2a>.579$ and $\sqrt{(2a)^2+(b+c)^2}>2.379$. The remaining distance
is $2b$ or $2c$. Since $\operatorname{Re}(\lambda^2)<0$, the table gives
$|\lambda^2+3/2|<.75$ for both pairs and $|\lambda^2+1|<.67,.78$
respectively. Consequently $\|V\|_\infty\le|\lambda|$ and
$\|J\|_1=(1+|\lambda|)(1+|\lambda^2+1|)$. In particular
$2\|V\|_\infty\|J\|_1/|P'(\lambda)|$ is bounded by
$2(1.15)(2.15)(1.67)/3.05<3$ and $2(1.233)(2.233)(1.78)/3.29<3$.
Summing each conjugate pair yields, for all real $t$,
$$
 \|e^{At}P_s\|\le3e^{-at},\qquad \|e^{At}P_u\|\le3e^{at}.            \tag{2}
$$

For the terminal equation let $v=a^2+b^2$, $h=3/2-v$, and set
$$
 B_*=\begin{pmatrix}-h&2a&1&0\\-\bar\omega-2av&-h-4a^2&0&1\end{pmatrix},
 \qquad
 B_0=10^{-5}\begin{pmatrix}
 -18162&57913&100000&0\\-87855&-51701&0&100000
 \end{pmatrix}.
$$
Both rows of $B_*$ annihilate the stable pair by the quadratic factor,
and the last two columns give rank two. Hence $\ker B_*=\operatorname{ran}P_s$.
Using $1.31828<v<1.31844$ gives
$\|B_0-B_*\|\le10^{-3}$ and $\|B_0\|,\|B_*\|\le4$.
These bounds concern the four-coordinate matrices. The five-coordinate
map in `boundary` is $10^5B_0 L$.

## 3. Trial family and finite tests

On the three successive regions $[0,4],[4,8],[8,48]$ use 16, 8 and 40
equal steps respectively. Each local coordinate is $t=m(s-s_i)\in[0,1]$
where $m=4,2,1$ respectively. Let $Y,W$ be the continuous piecewise
polynomials produced by `poly2` and `generate` of degrees at most
56 and 34, respectively. The two columns of $W$ are continued across
every junction along with $Y$. Their fifth coordinates are constant.
Write $Y=(K,P,F_0,G_0,\bar\omega)$. The signed interval for a polynomial
$\sum a_j t^j$ is
$$
 [a_0+\textstyle\sum_{j>0}\min(a_j,0),
  a_0+\textstyle\sum_{j>0}\max(a_j,0)].
$$
Write $M(u)$ for the larger absolute endpoint for a scalar polynomial $u$.
The program obtains $K_+=M(K)\le12/5$ and
$Z=\max_i\sum_j M(W_{ij})\le2$ separately on each segment.

The computed defect bound $\varepsilon$ satisfies
$$
      |f(Y)-Y'|+R\|Df(Y)W-W'\|\le\varepsilon.                        \tag{3}
$$
Primes denote derivatives in $s$, so the local derivative includes $m$.
In `residual` all coefficients use denominator $2q^3$. For example
the second component of each linearized right side is
$W_{3j}-3K^2W_{1j}/2$, and the last two nonconstant components are
$G_0W_{1j}+KW_{4j}+W_{5j}$ and $-F_0W_{1j}-KW_{3j}$.
The program sums absolute coefficients, then takes the maximum over
components for the state and separately for each column. The sum over
columns bounds the matrix norm. This checks (3) even if the Taylor
generator were replaced by another source of trial coefficients.

The terminal tests are
$$
 |X(Y(48))|\le3.5\cdot10^{-6},\qquad |B_0 X(Y(48))|\le10^{-10},
 \qquad \|I-B_0 L W(48)\|\le10^{-3}.                               \tag{4}
$$

## 4. One forward comparison

Let $y_\xi$ be the actual solution with the indicated initial data. On
its interval of existence write
$$
 y_\xi=Y+W\xi+(e_\xi,0),\qquad \Delta_\xi=W\xi+(e_\xi,0).
$$
The error is four-dimensional because the fifth equation is constant.
Its linear part is the upper left four-by-four block $A_Y$ of $Df(Y)$.
The forcing consists of the defects in (3), constant and linear in $\xi$,
and the nonlinear remainder
$$
 N(\Delta)=(0,-3K\Delta_1^2/2-\Delta_1^3/2,\Delta_1\Delta_4,
                       -\Delta_1\Delta_3).
$$
The defects have size and scaled seminorm at most $\varepsilon$. If both
increments have norm at most $d\le1/10$, then
$|N(\Delta)|\le4d^2$ and
$|N(\Delta)-N(\widetilde\Delta)|\le8d|\Delta-\widetilde\Delta|$,
using $|K|\le12/5$.

We use two norms $\rho$ on the four-dimensional error. In either norm
the constants $C,\mu$ below give
$$
 |e|\le\rho(e)\le C|e|,\qquad
 \rho(e(s))\le e^{\mu(s-s_i)}
   \left(\rho(e(s_i))+C\int_{s_i}^s |r(v)|\,dv\right)               \tag{5}
$$
for $e'=A_Y e+r$ on one segment.

* Up to $s=14$ use the Euclidean norm and $C=2$.
  Let $K_-$ be the distance from zero to the signed interval of $K$ and
  $d_0=\max(1-3K_-^2/2,3K_+^2/2-1)$. Take
  $2\mu=\max(d_0+M(F_0)+M(G_0),1+d_0,1+M(G_0))$.
  Indeed
  $$
  A_Y+A_Y^t=\begin{pmatrix}
  0&1-3K^2/2&G_0&-F_0\\
  1-3K^2/2&0&1&0\\G_0&1&0&0\\-F_0&0&0&0
  \end{pmatrix}.
  $$
  The maximum absolute row sum bounds the largest eigenvalue, so
  differentiation of the squared Euclidean norm gives (5).
* From $s=14$ use
  $\rho(e)=\sup_{t\ge0}e^{-at}|e^{At}e|$ and $C=6$ by (2).
  The semigroup grows by at most $e^{at}$ in this norm. With
  $d_1=M(K-1)$, take
  $$
  \mu=.29+6\max\left(\tfrac32(K_++1)d_1,\ d_1+M(G_0+\bar\omega),\
                                           d_1+M(F_0-1/2)\right).
  $$
  The maximum bounds $\|A_Y-A\|$ in the original maximum norm.
  Variation of constants with $A$, followed by Gronwall's inequality,
  proves (5). At the switch, before segment 30 in zero-based indexing,
  multiply the incoming bound by six once.

Initially $E=0$. On each segment with incoming error bound $E$ use
$$
 \mathcal A(D)= M_e\left(E+
          \frac C m\left(\varepsilon+8(ZR+D)^2\right)\right).
$$
Here $M_e$ rounds $((8+\mu/m)/(8-\mu/m))^4$ up to the grid $1/q$.
It bounds $e^{\mu/m}$ since the logarithm of this rational majorant has
derivative $64/(64-x^2)\ge1$ at $x=\mu/m\in[0,2)$.
The program rounds $1.01\mathcal A(0)$ up to the same grid to choose $D$
and checks
$$
                       \mathcal A(D)<D<10^{-9}.                    \tag{6}
$$
The outgoing bound for the next segment is $E=D$.

For every $\xi$, the error stays strictly below $D$ in $\rho$.
Otherwise (5) at first contact would imply $D\le\mathcal A(D)$.
The solution stays bounded and hence continues to the end of the segment.
For any two distinct parameters apply the same argument to the error
difference divided by $|\xi-\xi'|/R$. Before first contact its increment
difference divided by that number is bounded by $ZR+D$, and the individual
increments already obey this bound. The difference estimate for $N$ gives
the same $\mathcal A(D)$. Induction over the mesh proves that both
$|e_\xi|$ and $[e]$ stay below $10^{-9}$, with the bound understood
pointwise in $s$ in the maximum norm.

## 5. End matching

Put $x_\xi=X(y_\xi(48))$ and $z_\xi=\omega_\xi-\bar\omega$.
By (4), the error bound and $\|LW\|\le4$,
$$
 |x_\xi|\le3.7\cdot10^{-6},\qquad [x]\le1.21\cdot10^{-7},
 \qquad |z_\xi|,[z]\le R.                                          \tag{7}
$$
For $t\ge0$ use the integral equation
$$
 u(t)=e^{At}P_s x_\xi+
 \int_0^t e^{A(t-v)}P_s g(u(v),z_\xi)\,dv
 -\int_t^\infty e^{A(t-v)}P_u g(u(v),z_\xi)\,dv .
$$
On continuous functions with norm $\|u\|_w=\sup_{t\ge0} e^{t/5}|u(t)|$
the two convolution operators together have norm at most
$3(12+4)=48$ by (2), since $1/(a-1/5)<12$ and $1/(a+1/5)<4$.
On the ball of radius $b_0=1.2\cdot10^{-5}$ one has
$\|g(u,z)\|_w\le 2b_0^2+Rb_0$, with Lipschitz constants $5b_0+R$
and $b_0$ in $u,z$. Therefore
$$
 3\cdot3.7\cdot10^{-6}+48(2b_0^2+Rb_0)< b_0,\qquad
                 48(5b_0+R)<.003.
$$
The fixed point is differentiable by the integral equation and solves the
tail ODE. Its scaled seminorm in the weighted space satisfies
$$
 [u]_w \le
 \frac{3\cdot1.21\cdot10^{-7}+48 b_0 R}{1-48(5b_0+R)}
 <4\cdot10^{-7}.
$$
Write $u(0)=P_s x_\xi+U_\xi$. Only the unstable integral contributes
to $U$, so
$$
 |U_\xi|\le12(2b_0^2+Rb_0)<3.5\cdot10^{-9},\qquad
 [U]\le12((5b_0+R)[u]_w+b_0R)<3\cdot10^{-10}.
$$

Define $\Psi(\xi)=\xi-B_* x_\xi+B_*U_\xi$.
Writing $(e_\xi,0)$ for the terminal error gives the exact expansion
$$
 \Psi(\xi)=(I-B_0LW(48))\xi -B_0 X(Y(48))
   -B_0 e_\xi+(B_0-B_*)x_\xi+B_*U_\xi ,
$$
where $L(e_\xi,0)=e_\xi$. In particular
$$
\begin{aligned}
 |\Psi(\xi)|&\le .001R+10^{-10}+4\cdot10^{-9}
      +.001\cdot3.7\cdot10^{-6}+4\cdot3.5\cdot10^{-9}<R,\\
 [\Psi]&\le .001R+4\cdot10^{-9}+.001\cdot1.21\cdot10^{-7}
                          +4\cdot3\cdot10^{-10}< R/5 .
\end{aligned}
$$
There is a fixed point by contraction. Then $x_\xi-U_\xi\in\ker B_*$
and $U_\xi\in\operatorname{ran}P_u$, so $x_\xi=P_s x_\xi+U_\xi=u(0)$.
This matches the solution smoothly to the tail and proves (1).
The initial conditions and uniqueness extend the solution by reflection.

## 6. Zeros and use in the closed evolution

The checker bounds $P<-2$ on the first quarter step and $K<-.1$ on
steps 1 through 9. On step 10 it verifies $P>1$ and $K(1/2)>.05$ in
the local coordinate. On all further steps it verifies $K>.1$.
The true coordinates differ by at most $2R+10^{-9}$.
Since $k'=p$, this proves a unique positive zero between $2.5$ and
$2.625$, and that zero is simple. There are no later zeros by (1).
Reflection and the nonzero initial slope give the full count.

The initial data lie in the parameter intervals of Part I. In particular
$0<\omega<1/8$. At $s\ge112$, (1) implies the bound
$2\cdot10^{-10}e^{-(s-112)/8}$ used for the original profile.
The ODE gives exponential convergence of every fixed positive derivative
by differentiation, and $k(0)=k''(0)=0$. Thus the reconstruction and
balance laws of Part I, Sections 6–7, apply. The half-line construction
in [Part II](LogarithmicClosedFlow.md) and the whole-line construction
in [Part III](AllTurning.md) require these profile properties and permit
constants depending on the fixed profile. Their choice of a sufficiently
late starting length remains available. In the six-inflection argument
the zero count above replaces the old finite sign test. The resulting
coefficient in the length law is $2^{5/4}\omega$ for the frequency of this
profile. No identification of two separately constructed profiles is needed.

This is a computer-assisted proof with an external rational checker.
The existing [Lean matching theorem](Matching.md) uses a different finite
input. The present verification does not construct that input.
