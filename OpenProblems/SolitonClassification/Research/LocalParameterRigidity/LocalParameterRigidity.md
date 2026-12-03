# A nonconstant curvature arc identifies the similarity generator

Let $k$ be the signed curvature of a smooth arclength-parametrized planar similarity profile on an open interval $I$. For any curvature function write $F=k''+k^3/2$ and

$$
P=kF''-k'F'+k^3F,\qquad D=k^2k''-2k(k')^2.
$$

The intrinsic scalar equation with dilation and angular rates $a,b$ is $P=ak^2+bk'$. If $k$ is nonconstant on $I$, then the pair $(a,b)$ is unique. Moreover, $I$ contains a point with $D\ne0$, and at each such point

$$
a=\frac{P k''-P' k'}{D},\qquad
b=\frac{k^2P'-2kk'P}{D}.
$$

These formulas use curvature derivatives through order five at one point. They apply to intervals containing inflections, to open profiles, and to all periods of closed profiles. On any nonconstant actual profile with $a>0$, the points where $D\ne0$ form an open dense set.

## Excluding Riccati curvature

Suppose $k'=c k^2$ on an open set. Then $F=H k^3$ with $H=2c^2+1/2$, $F'=3Hc k^4$, and $F''=12Hc^2 k^5$. The scalar similarity equation gives

$$
G k^6=(a+cb)k^2,\qquad G=(1+9c^2)H>0.
$$

Differentiate this identity, multiply by $k$, and subtract $2k'$ times the identity. The result is $4G k^6 k'=0$. Wherever $k\ne0$ this gives $k'=0$. At a zero of $k$, the assumed Riccati equation gives $k'=0$ as well. Thus no nonconstant similarity arc has $k'=c k^2$. In particular a genuine logarithmic spiral cannot occur even as a subarc. Indeed, for $X(t)=r_0 e^{(h+i)t}$ with $r_0>0$ and $h\ne0$, arclength differentiation gives $k=(r_0\sqrt{1+h^2})^{-1}e^{-ht}$ and $k'=-h k^2$. The calculation is invariant under translations and rotations of the arc.

If two parameter pairs give the same scalar equation, their difference satisfies $(a-A)k^2+(b-B)k'=0$. If $b\ne B$ this is a Riccati equation and forces constant curvature. If $b=B$, a point with $k\ne0$ gives $a=A$. This proves local uniqueness.

## Finding a regular measurement point

Suppose $D=0$ on the interval. Around any point where $k\ne0$, choose a small interval on which $k$ stays nonzero. There $(k'/k^2)'=D/k^4=0$, so $k'/k^2$ is constant. The preceding argument shows $k'=0$ there. Consequently $(k^2)'=0$ everywhere on $I$, including the zero set. On the connected interval $k^2$ is constant, and continuity forces $k$ itself to be constant. This contradicts the hypothesis. At a regular point, differentiate $P=ak^2+bk'$ once and solve the two linear equations. Their determinant is exactly $D$.

For a profile with $a^2+b^2>0$, the same point also determines the expansion center relative to the measured arc. Write $X-C=pN+qT$ for the unknown center $C$. The two equations are $ap+bq=-F$ and $-bp+aq=(F'+b)/k$. A regular point has $k\ne0$. Solving gives

$$
p=\frac{-aF-b(F'+b)/k}{a^2+b^2},\qquad
q=\frac{-bF+a(F'+b)/k}{a^2+b^2},
\qquad C=X-pN-qT .
$$

The datum consists of a point, its unit tangent and signed curvature jet. The statements classify parameter identifiability on a given arc. The existence and classification of all closed similarity profiles require additional arguments.

For the density claim, constant curvature $c$ on any subinterval gives constant $F=c^3/2$ there. If $c\ne0$, the displayed inversion for $p,q$ shows that both are constant. With $v=0$, the full support state is an equilibrium there. Uniqueness of the polynomial ODE extends this same state throughout the maximal interval. If $c=0$, the local identities $F=F'=0$ give $b=0$ and $p=0$, since $a>0$. Starting from any such state at $s_0$, the globally explicit solution has $k=v=p=0$ and $q=q(s_0)+s-s_0$. Uniqueness again extends it. A nonconstant actual profile can therefore have no constant curvature subinterval. Every open subinterval contains a point with $D\ne0$, and continuity makes this set open.
