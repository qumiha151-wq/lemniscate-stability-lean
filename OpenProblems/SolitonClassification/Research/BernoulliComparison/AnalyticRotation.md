# A centered low-bending profile cannot rotate

**Theorem.** Let $X$ be a smooth closed immersed planar similarity profile of the free elastic flow. Suppose
$$
                U=L\int k^2\,ds\le36\pi
$$
and some inflection of $X$ lies at the similarity center. The angular coefficient is zero and the curve is a once-covered Bernoulli lemniscate, up to similarity.

This proof removes the two-parameter return calculation in [the earlier proof](../CenteredShooting/CenteredRotation.md). Its main step is a reflection estimate on a returning arc. We do not assume a sign for curvature, a nonzero initial curvature slope, or monotonicity of the tangent angle. The proof uses the [angular proximity lemma](ReturningAngleModes.md) and, after eliminating rotation, [the pure dilation comparison](AnalyticCentered.md). It is a written proof. The full argument has not yet been formalized in Lean.

## A returning arc of length one

Place the center at zero and use the initial inflection as arclength origin. Normalize the positive dilation coefficient to one and call the ratio of angular to dilation coefficient $b$. Central inversion combined with reversal of arclength preserves the initial data and the similarity equation at every pitch. Uniqueness gives $X(-s)=-X(s)$ and $k(-s)=-k(s)$. Hence at $d=L/2$ the curve returns to zero with curvature zero. Rescale this arc to unit length, writing $x(t)=X(dt)/d$ for $0\le t\le1$. Let $\theta$ be its tangent angle, rotated to have mean zero. Use
$$
 \tau=x',\quad N=J\tau,\quad \kappa=\theta',\quad H=-x\cdot N,\quad Q=x\cdot\tau,\quad
 \mathcal F=\kappa''+\kappa^3/2=d^4(H-bQ),\qquad E=\int\kappa^2=U/4\le9\pi .
$$
All integrals and norms in this proof use the unit interval unless specified. Both $x$ and $\kappa$ vanish at the ends. The identities
$$
 H'=\kappa Q,\quad Q'=1-\kappa H,\quad
 W'=\mathcal F N,\qquad W=\tfrac12\kappa^2\tau+\kappa' N
$$
imply
$$
 \int \kappa H=1,\quad \int\kappa Q=0,\quad
 \int \mathcal F H=E/2,\quad \int\mathcal F Q=0 .
$$
For the last two equalities integrate the derivatives of $W\cdot x$ and $W\cdot Jx$ and use $\int\kappa'=0$. It follows that
$$
 \int\mathcal F^2=d^4 E/2,\qquad \int\mathcal F\kappa=d^4,\qquad
 d^4\le E^2/2<400,\qquad b\|Q\|_2^2=\langle H,Q\rangle .                \tag{1}
$$

We need one geometric estimate. Put $r=\|Q\|_2$. Integration by parts with $Q=(|x|^2)'/2$ gives
$$
 \frac1E+r^2\le \|H\|_2^2+r^2=\int |x|^2
 =-2\int(t-1/2)Q\le r/\sqrt3 .
$$
Here the first bound uses $\int\kappa H=1$. Since $E<28.28$, the quadratic implies $r>0.0695$ and
$$
                           \|H\|_2/r<2.71 .                           \tag{2}
$$

## The part of the equation that changes under reflection

Subscripts $\mathrm e,\mathrm o$ mean even and odd parts under $t\mapsto1-t$. Write
$$
 m=\theta_{\mathrm e},\quad q=\theta_{\mathrm o},\quad p=m',\quad K=q'.
$$
Thus $p$ is odd and vanishes at both endpoints and at the midpoint. The odd equation is
$$
 p''+Vp=d^4(H_{\mathrm o}-bQ_{\mathrm o}),\qquad V=\tfrac32K^2+\tfrac12 p^2.    \tag{3}
$$
The [angular proximity lemma](ReturningAngleModes.md) supplies
$$
 |\langle p,\sqrt2\sin(2\pi t)\rangle|\le0.19\|p\|_2,\qquad
 \|K-\psi'\|_2^2+\|p\|_2^2=\|\theta'-\psi'\|_2^2<0.493^2,               \tag{4}
$$
where $\psi$ is a suitably signed Euler figure-eight angle on a unit returning arc. The first bound gives, using the zero mean of $m$ and the fact that its remaining cosine modes have frequencies at least $4\pi$,
$$
             \|m\|_2\le\frac{\sqrt{1+3(0.19)^2}}{4\pi}\|p\|_2 .         \tag{5}
$$

The pitch need not be estimated separately. By (1) and completion of a scalar square,
$$
 \begin{aligned}
 \|H_{\mathrm o}-bQ_{\mathrm o}\|_2^2
 &\le \|H_{\mathrm o}\|_2^2-b^2 r^2+2b\langle H_{\mathrm e},Q_{\mathrm e}\rangle\\
 &\le \|H_{\mathrm o}\|_2^2+(\|H\|_2/r)^2\|Q_{\mathrm e}\|_2^2 .
 \end{aligned}                                                        \tag{6}
$$
To bound the right hand side, express the support coordinates in the tangent frame,
$$
       Q(t)+iH(t)=\int_0^t e^{i(\theta(t)-\theta(u))}\,du .
$$
The angle $-\theta(1-t)=q(t)-m(t)$ produces support coordinates $-Q(1-t)+iH(1-t)$ by closure. Taking half the difference of the two formulas and using $|\sin v|\le |v|$ gives
$$
     |Q_{\mathrm e}(t)+iH_{\mathrm o}(t)|^2
                 \le t\int_0^t (m(t)-m(u))^2\,du .
$$
Integrate on $[0,1/2]$, use $t\le1/2$, then double by reflection. The resulting triangle integral is half of the corresponding square integral. Since $m$ has mean zero on each half,
$$
       \|Q_{\mathrm e}\|_2^2+\|H_{\mathrm o}\|_2^2
                       \le\tfrac14\|m\|_2^2 .
$$
Together (1), (2), (5) and (6) give
$$
          d^4\|H_{\mathrm o}-bQ_{\mathrm o}\|_2
          \le 200\cdot 2.71\,\frac{\sqrt{1+3(0.19)^2}}{4\pi}\|p\|_2
          \le45.5\,\|p\|_2 .                                         \tag{7}
$$

## A lower bound from the first two sine modes

Suppose $p\ne0$ and write $u=p/\|p\|_2$, $D=\|u'\|_2^2$. Use the orthonormal basis $s_j=\sqrt2\sin(2\pi jt)$ of the odd subspace. Split
$$
           u=v+w,\qquad v=a s_1+c s_2,\qquad w\perp s_1,s_2,\qquad z=\|w\|_2 .
$$
By (4), $|a|\le0.19$, so
$$
 D\ge16\pi^2-12\pi^2 a^2+20\pi^2 z^2\ge153.5+197z^2 .
$$
Also $\|u\|_\infty^2\le\sqrt D/2$. Indeed on each half integrate $(u^2)'$ from both zero endpoints to the point under consideration and average the bounds. The $L^2$ norms of $u$ and $u'$ there are $1/\sqrt2$ and $\sqrt{D/2}$.

For the Euler reference of (4) set $V_*=\tfrac32\psi'^2$. By the reference equation and the cosine projection in the [lemma](ReturningAngleModes.md),
$$
 V_*=\tfrac32 E_*+3\lambda\cos\psi
      =v_0+2v_1\cos(2\pi t)+R,\quad
 42<v_0<42.2,\quad |v_1|<26.5,\quad \|R\|_2<8.3,\quad V_*\le107 .
$$
In detail, $E_*\in(28.1099,28.11)$, $\lambda<21.56$, $\|\cos\psi\|_2=1/\sqrt3$, and the cosine tail beyond frequency $2\pi$ has norm below $0.128$. The mean of $R$ vanishes.

We claim
$$
                    \int V_* u^2\le 60+82z+65z^2 .                   \tag{8}
$$
First, $\int 2\cos(2\pi t)v^2=2ac$ and
$$
 \|v^2-\|v\|_2^2\|_2^2=\tfrac12(a^2+c^2)^2+3a^2c^2<0.78^2 .
$$
Thus $\int V_* v^2\le42.2-42z^2+53(0.19)+8.3(0.78)<60-42z^2$. For the cross term, the projection of $2\cos(2\pi t)v$ onto the high modes is just $c s_3$. Also $\|v\|_\infty\le\sqrt2(1+0.19)<1.69$. Hence $|\int V_*vw|\le(26.5+8.3\cdot1.69)z<41z$ for $z>0$, and the term vanishes at $z=0$. The tail contributes at most $107z^2$, proving (8).

Apply $(x+y)^2\le1.18x^2+(1+1/0.18)y^2$ to $K=\psi'+(K-\psi')$. By (4) and the supremum bound,
$$
 \int V u^2\le1.18\int V_* u^2+
       \frac34(1+1/0.18)(0.493)^2\sqrt D
       \le1.18(60+82z+65z^2)+1.2\sqrt D .
$$
Use $\sqrt D\le(D+169)/26$ to obtain
$$
 D-\int V u^2\ge
 (1-1.2/26)(153.5+197z^2)-1.2\cdot169/26-1.18(60+82z+65z^2)>46 .       \tag{9}
$$
The last quadratic has constant term above $67.8$, linear coefficient $-96.76$ and leading coefficient above $111.2$.

Multiplying (3) by $-p$ and integrating by parts bounds the left side of (9) by $45.5$ via (7), a contradiction. Hence $p=0$. Equation (7) now gives $H_{\mathrm o}-bQ_{\mathrm o}=0$ and the triangle estimate gives $H_{\mathrm o}=Q_{\mathrm e}=0$ since $m=0$. As $\|Q\|_2>0$, we have $b=0$.

## Consequences

The [pure dilation theorem](AnalyticCentered.md) gives the asserted identification. Thus the full centered theorem admits a proof without numerical shooting, including the possibility of a rotating generator at the outset.

In conjunction with the earlier [low-bending geometry](../LowBending/LeastProfileGeometry.md) and [one-turn exclusion](../LowBending/OneTurnThreshold.md), this replaces the return-map step for profiles with a nonidentity rotation of the image. A symmetry of the image and rotation in the similarity generator are different notions. The later [classification under the same energy cap](LeastNoncircle.md) proves that the centered inflection exists for every noncircular profile in this range.
