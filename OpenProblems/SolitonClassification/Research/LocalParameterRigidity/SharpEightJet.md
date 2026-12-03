# Eight curvature derivatives suffice at every point, and seven can fail

Let $X$ be a nonconstant-curvature planar similarity profile with positive dilation rate $a$ and angular rate $b$. At every material point the signed arclength curvature jet $(k,k',\ldots,k^{(8)})$ determines $a,b$ and the whole marked support trajectory. Two profiles with positive dilation and different rates can have identical jets through order seven. Thus eight is the smallest uniform order. On an open dense set of points five derivatives suffice. The sharpness examples exist on the whole real arclength line. Their periodicity is unrestricted.

## Linear measurements

Write

$$
P=k k^{(4)}-k'k'''+\tfrac32 k^2(k')^2+\tfrac52 k^3 k''+\tfrac12 k^6 .
$$

The scalar similarity equation is $P=ak^2+bk'$. For a nonnegative integer $j$, evaluate the row $((k^2)^{(j)},k^{(j+1)})$ at the measured point. Its scalar product with $(a,b)$ is $P^{(j)}$. Two linearly independent rows determine both unknowns by a two-by-two real linear solve.

### Points of nonzero curvature

Suppose $K=k(s_0)\ne0$ and put $c=k'(s_0)/K^2$. If rows zero through four were all collinear, their common null direction gives

$$
(k'-ck^2)^{(j)}(s_0)=0,\qquad 0\le j\le4.
$$

By successive differentiation, the derivatives of $k$ through order five at $s_0$ would equal those of $g(s)=K/(1-cK(s-s_0))$. Indeed $g(s_0)=K$ and each successive derivative is fixed by the preceding ones and the displayed identities. For this test function, with $G=(2c^2+1/2)(1+9c^2)>0$,

$$
P(g)-ag^2-bg'=Gg^6-(a+cb)g^2.
$$

The scalar residual and its derivative at $s_0$ depend only on derivatives through order five. Both must vanish for $g$ at that point. Multiplying the derivative by $K$ and subtracting $2g'(s_0)$ times the value yields $4G K^6g'(s_0)=0$. Thus $c=0$ and $k',k'',k''',k^{(4)}$ vanish at the point. The scalar equation gives $a=K^4/2$. With $F=k''+k^3/2$ one has $F=K^3/2$ and $F'=0$ there. Solving $ap+bq=-F$, $-bp+aq=(F'+b)/K$ gives $p=-1/K$, $q=0$. The full support ODE now vanishes at the initial state, giving a circle by uniqueness. This contradicts nonconstant curvature. Therefore two of rows zero through four are linearly independent. Their right sides $P^{(j)}$ use at most eight derivatives.

### Inflections

If $k(s_0)=0$, let $m$ be the order of this zero. One has $1\le m\le3$. Indeed, if $k=k'=k''=0$, then $k'''=-b$. If that also vanishes, $b=0$ and $ap=0$ give $p=0$. The physical orbit with this initial state is a straight line through the center, in contradiction to nonconstant curvature.

At a zero of order $m$, row $m-1$ has first component zero and second component $k^{(m)}\ne0$. Row $2m$ has nonzero first component $\binom{2m}{m}(k^{(m)})^2$. On every differentiated term of $k k^{(4)}-k'k'''$ in $P^{(2m)}$, the first factor must use at least $m$ derivatives of $k$, or at least $m-1$ differentiations of $k'$, to contribute at the point. The highest curvature derivative that can occur is consequently $m+4\le7$. The remaining terms use derivatives of order at most $2m+2$ even without cancellations, and every potentially higher factor in $k^3k''$ is multiplied by an undifferentiated zero factor. More explicitly, for a nonzero Leibniz term of $k^3k''$ the three curvature factors consume at least $3m$ differentiations, so every such term vanishes at order $2m$. The same count gives vanishing at this order for $k^6$. For $k^2(k')^2$ a nonzero term consumes at least $4m-2$ differentiations, exceeding $2m$ when $m>1$, and for $m=1$ only derivatives of order at most three can enter. The second row component uses order $2m+1\le7$. Thus at an inflection all measurements require at most seven derivatives, including both row entries and right sides.

## Reconstruction of the entire marked orbit

Let $F=k''+k^3/2$ and $H=aq-bp$. The first-order equations give $F'+b=kH$ and $H'=a-kF$. For $k\ne0$ this immediately gives $H$. If $k$ vanishes to order $m$ at the marked point, differentiating the first identity $m$ times gives $H=F^{(m+1)}/k^{(m)}$. At a simple, double, or triple zero this reduces respectively to $H=k^{(4)}/k'$, $H=k^{(5)}/k''$, or $H=k^{(6)}/k'''$. Also $b=-k'''$ at every inflection. With the measured $a,b$ one recovers the complete initial state from

$$
v=k',\qquad
p=(-aF-bH)/(a^2+b^2),\qquad q=(-bF+aH)/(a^2+b^2).
$$

Uniqueness of the autonomous polynomial ODE proves equality of the complete support trajectories after aligning their marked arclength points. Integrating $\theta'=k$ and substituting $X=qT+pN$ gives equality of the physical curves up to translation of the center and an orientation-preserving rotation. This describes congruence for marked, oriented, arclength-parametrized material curves. Spatial closure still requires a separate return condition.

There is an explicit membership test even for a proposed jet whose physical origin is unknown. Use the independent rows to solve for $a,b$, recover $p,q$, and compute the nine curvature derivatives of that physical initial state. Accept exactly when all nine values match the input and $a>0$. On the nonconstant locus this gives a finite piecewise rational inverse to the polynomial map from $(a,b,k,v,p,q)$ to the eight-jet. Thus the image, which parametrizes marked nonconstant profiles, is semialgebraic. Constant-curvature circles have $a=k^4/2$, $v=q=0$, $p=-1/k$, with arbitrary $b$. Straight lines have $k=v=p=b=0$, with arbitrary positive $a$ and arbitrary marked $q$. Exact rational input can be tested with the accompanying Python script, which independently replays the ODE by Taylor coefficient convolution.

## Sharp orders at inflections

Write $k_j=k^{(j)}(s_0)$. At any inflection $b=-k_3$. For a simple inflection, $H=k_4/k_1$ and $a=(k_5+3k_1^3-k_2H)/(2k_1)$. For a double inflection, $H=k_5/k_2$ and $a=(k_6-k_3H)/(3k_2)$. For a triple inflection, $H=k_6/k_3$ and $a=k_7/(4k_3)$. These formulas follow by differentiating $F'=kH-b$ and $H'=a-kF$ at the zero.

Each order is necessary for some complete physical profiles. In each row below take dilation values $a=1$ and $a=2$. The two initial states have the displayed common derivatives up to the listed order. The first differing derivative is given in the last column.

| Inflection order | $b$ | $(k,v,p,q)$ at zero | Shared curvature derivatives | First unequal derivative |
| --- | --- | --- | --- | --- |
| 1 | 0 | $(0,1,0,0)$ | orders $0$ through $4$ | $k_5=2a-3$ |
| 2 | 0 | $(0,0,-1/a,0)$ | orders $0$ through $5$ | $k_6=3a$ |
| 3 | 1 | $(0,0,0,0)$ | orders $0$ through $6$ | $k_7=-4a$ |

## An exact pair with the same seven-jet

For $k'=v$, $v'=-k^3/2-ap-bq$, $p'=-kq$, $q'=1+kp$, take the following two initial states at $s=0$.

| $a$ | $b$ | $k$ | $v$ | $p$ | $q$ |
| --- | --- | --- | --- | --- | --- |
| $25$ | $0$ | $1$ | $1$ | $-1/10$ | $3/10$ |
| $24$ | $1$ | $1$ | $1$ | $-137/1154$ | $403/1154$ |

The polynomial differential equations have unique real analytic solutions. They extend globally for arbitrary real $a,b$ and initial state. Indeed, $U=(1+p^2+q^2)^{1/2}$ satisfies $|U'|\le1$, and $V=(1+k^4/4+v^2)^{1/2}$ satisfies $|V'|=|(ap+bq)v|/V\le(|a|+|b|)U$. Thus all four state coordinates stay bounded on every finite time interval. Given the tangent angle $\theta' = k$, reconstruct $X=qT+pN$ with $T=(\cos\theta,\sin\theta)$ and $N=iT$. The two support equations give $X'=T$, so these initial values give actual complete similarity profiles. At the origin the successive curvature derivatives for both through order seven are

$$
(1,\ 1,\ 2,\ 6,\ 24,\ 20,\ -80,\ -910).
$$

Their eighth derivatives are $-7730$ and $-7830$, respectively. The coefficients are obtained by successively applying the exact physical polynomial vector field to its curvature coordinate. The different pairs of rates exclude any seven-jet rule that applies to all local solutions.
