# Matching curvature across one radial extremum forces reflection

Let $X(s)$ be an arclength-parametrized planar similarity profile, with origin at the similarity center, dilation rate $a>0$, and angular rate $b$. Set $T=X'$, $N=iT$, and use the signed curvature $T'=kN$. The variables $v=k'$, $p=X\cdot N$, and $q=X\cdot T$ satisfy

$$
k'=v,\qquad v'=-k^3/2-ap-bq,\qquad p'=-kq,\qquad q'=1+kp.
$$

The statements below are local except for continuation of reflection, which holds throughout the common interval of existence and on the whole real line for complete profiles. The proof allows arbitrary angular rates, arbitrary arclength periods, and no prior symmetry assumptions.

## The two branches

Write $R=|X|^2=p^2+q^2$, so that $R'=2q$. Place $s=0$ at any local extremum of $R$ on a noncircular support. We will show the extremum is isolated. For each sufficiently small $s>0$ there is a unique nearby $\tau(s)<0$ with $R(\tau(s))=R(s)$. In the following table $k,p,v$ denote their values at zero, $m=1+kp$, and $d=-k^3/2-ap$.

| Initial values | Leading radius term $R(s)-R(0)$ | Difference $k(s)-k(\tau(s))$ |
| --- | --- | --- |
| $m\ne0,\ v\ne0$ | $m s^2$ | $2v s+O(s^2)$ |
| $m\ne0,\ v=0$ | $m s^2$ | $-bm s^3/3+O(s^4)$ |
| $m=0$ | $pd s^4/12$ | $-bpd s^5/70+O(s^6)$ |

In the third row $v=0$ and $pd\ne0$ follow from the extremum and the noncircle assumption. When $b=v=0$ the two curvatures agree exactly.

Consequently a noncircular support has the same curvature on the two local branches as a function of radius at one turn if and only if $b=0$ and $v=0$ there. Matching the normal support $p=X\cdot N$ on these branches is an equivalent criterion. Such a turn is a global reflection axis on a complete profile. For a rotating noncircle every radial extremum has unequal branch curvatures, with first nonzero term of order one, three, or five. Whether every noncircular periodic profile has a turn with matching curvature remains open.

The corresponding leading terms of $p(s)-p(\tau(s))$ in the three rows are $-2mv s^3/3$, $b m^2 s^5/15$, and $b p^2d^2 s^9/3780$. Thus at any radial extremum where $k'=0$ on a rotating noncircle, the sign of the forward-minus-backward normal support equals the sign of the angular rate. The sign rule holds at minima and maxima, including quartic turns.

## Proof

At the extremum $q=0$. Differentiating the physical equations yields $R''=2m$ and $R'''=2pv$. If $m=0$, then $kp=-1$ and $p\ne0$. An extremum with zero second derivative has zero third derivative, whence $v=0$. If also $d=0$, all four right-hand sides vanish. Uniqueness gives the equilibrium support $kp=-1$, $k^4=2a$, $q=v=0$, which is a centered circle. Thus $d\ne0$ in the third row.

At $q=v=0$ the curvature satisfies $k'''=-bm$. At $m=q=v=0$ the higher derivatives are

$$
R^{(4)}=2pd,\quad R^{(5)}=0,\quad R^{(7)}=-2bp^2d,
\qquad k''=d,\quad k'''=0,\quad k^{(5)}=-bpd.
$$

These identities follow by applying the polynomial directional derivative $D=v\partial_k+(-k^3/2-ap-bq)\partial_v-kq\partial_p+(1+kp)\partial_q$ to $R$ and $k$. The exact rational-polynomial script accompanying this note also reduces the resulting expressions modulo $q=v=0$ and $kp=-1$.

Since the first nonzero radius term has even order $e=2$ or $e=4$ and nonzero coefficient $A$, Taylor's theorem gives $R'(s)=eA s^{e-1}+O(s^e)$. The function is strictly monotone on each side. Its ranges contain the same one-sided neighborhood of $R(0)$, which proves existence and uniqueness of $\tau$ and $\tau(s)/s\to-1$. Using the mean value theorem between $-s$ and $\tau(s)$, with $R(s)-R(-s)=O(s^{e+1})$, first gives $\tau=-s+O(s^2)$. This proves the first row using $k'=v$.

If $m\ne0$ and $v=0$, then $R'''=0$. Consequently $R(s)-R(-s)=O(s^5)$, so the same mean value argument gives $\tau=-s+O(s^4)$. Since $k'(0)=0$, the resulting change in $k(-s)$ is $O(s^5)$. The cubic term of $k(s)-k(-s)$ is $k'''s^3/3=-bm s^3/3$, proving the second row.

In the remaining case let $A=pd/12$ and $B=-bp^2d/2520$. Smoothness and $R^{(5)}=0$ give $R(s)-R(-s)=2Bs^7+O(s^8)$. In the mean value formula for $R(\tau)-R(-s)$ the derivative is $-4As^3+O(s^4)$ because $\tau=-s+O(s^2)$. Hence

$$
\tau=-s-\frac{B}{2A}s^4+O(s^5)
     =-s+\frac{bp}{420}s^4+O(s^5).
$$

The odd part $k(s)-k(-s)$ has coefficient $k^{(5)}/60=-bpd/60$ at order five. Also $k'(-s)=-ds+O(s^2)$, so correcting from $-s$ to $\tau(s)$ adds $bpd/420$ to that coefficient. Their sum is $-bpd/70$.

If the two branches have equal curvature, the first row excludes $v\ne0$ and the remaining rows force $b=0$.

There is also a differential proof that includes the criterion using normal support alone. Away from the turn the two radius branches are regular. Along each branch $dp/dR=p'/R'=-k/2$. Thus matching curvature gives matching normal support by integration from the turn, and matching normal support gives matching curvature by differentiation. Since $q^2=R-p^2$ and the two values of $q$ have opposite signs, normal-support matching gives $q(\tau(s))=-q(s)$. Differentiating $R(\tau(s))=R(s)$ now yields $\tau'=-1$, hence $\tau=-s$. Curvature and normal support are locally even, and tangential support is locally odd. Evaluating $k''+k^3/2=-ap-bq$ on the two sides forces $bq=0$, and the regularity of either open branch implies $b=0$. Evenness of curvature gives $v(0)=0$.

More quantitatively, write $\Delta k=k(s)-k(\tau(s))=H s^j+O(s^{j+1})$ and $R-R(0)=A s^e+O(s^{e+1})$. Then $(p(s)-p(\tau(s)))'=-\Delta k\,R'/2$. Integration from zero gives $-eAHs^{e+j}/(2(e+j))+O(s^{e+j+1})$, yielding the three signed normal-support terms above.

Conversely, at $b=0$ the map $(k,v,p,q)(s)\mapsto(k,-v,p,-q)(-s)$ preserves the ODE. At $q=v=0$ it preserves the initial state, so uniqueness forces $k,p$ even and $v,q$ odd. In particular $R$ is even and $\tau=-s$. To recover the geometric axis, reflect the image across the line through the origin in direction $N(0)$ and reverse arclength. Since $X(0)=pN(0)$, this operation fixes the initial point and tangent. Its signed curvature equals $k(-s)=k(s)$. The Frenet equations with identical initial data give identical curves. This argument also applies at a turn with $p=0$.

## The other arclength action of a mirror

A planar reflection of an arclength-parametrized curve may act on the parameter by $s\mapsto c-s$ or by $s\mapsto s+c$. In the first case signed curvature satisfies $k(c-s)=k(s)$. In the second it satisfies $k(s+c)=-k(s)$, since the reflection reverses the orientation of the plane and the parameter orientation is preserved. Neither action can occur on a nonconstant profile with $b\ne0$, even without prescribing the mirror line or a period. For the first action the scalar curvature equation is invariant under time reflection with $b\mapsto-b$. For the second action translation preserves the parameters and replacing $k$ by $-k$ takes $b$ to $-b$. Thus either identity makes the same $k$ solve the equation for $b$ and $-b$. Subtraction gives $2bk'=0$, which forces $b=0$ for nonconstant $k$. This conclusion concerns symmetries admitting an arclength action on the parametrized immersion.

## Verification scope

Lean verifies the physical radius and curvature derivatives, arbitrary-rate support uniqueness, the equilibrium case, and global reflection from matching curvature or normal support on regular opposite branches. Those two branch-matching theorems take a differentiable interior pairing extending continuously to the turn and a common outer endpoint. Restricting to a smaller closed interval always supplies the latter endpoint. The existence of the pairing at every turn, the three asymptotic orders and the geometric reconstruction are proved above. The mirror exclusion for both parameter actions is also verified in Lean.
