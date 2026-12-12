# Half-period symmetry and absence of rotation at low bending

**Theorem.** Every smooth closed immersed free-elastic similarity profile with turning number zero and $U=L\int k^2\,ds\le36\pi$ admits a reflection in a line through the similarity center. This reflection is realized by shifting arclength by half the period. The angular coefficient of its similarity generator vanishes. No centered inflection is assumed.

This is a written proof, using [full-period angular proximity](PeriodicAngleModes.md) and the [high-frequency energy estimate](HalfShiftEnergy.md). Throughout, $t=2s/L$ and integration is normalized by $\langle f\rangle=\tfrac12\int_0^2 f(t)\,dt$. All norms without a subscript are normalized $L^2$ norms. The subscript $[j]$ denotes the whole frequency $j\pi$, including its sine and cosine. Subscripts $\mathrm e,\mathrm o$ denote the even and odd **frequencies**, equivalently the two projections for $t\mapsto t+1$.

## Coordinates and the translation terms

Use the phase and mean normalization of the full-period estimate, with tangent angle $\theta=q+m$ where $q=\theta_{\mathrm o}$, $m=\theta_{\mathrm e}$. Write
$$
 T=(C,S)=(\cos\theta,\sin\theta),\quad N=JT,\quad
 x=\mathcal A T,\quad H=\det(x,T),\quad Q=x\cdot T .
$$
Here $\mathcal A$ takes the periodic primitive after subtracting the mean and sets its mean to zero. On all functions its $L^2$ operator norm is $1/\pi$. On even frequencies it is $1/(2\pi)$. The corresponding $L^2$ to supremum bounds are $1/\sqrt3$ and $1/\sqrt{12}$ by Cauchy–Schwarz on the Fourier series. On odd frequencies the supremum bound is $1/2$. These bounds hold for vector functions by testing against constant unit vectors.

We have placed the arclength centroid at zero, which need not be the similarity center. With $\kappa=\theta'$ the equation is
$$
 F=\kappa''+\kappa^3/2=\Lambda Y,\qquad
 Y=H+hS+jC+bQ,\qquad \Lambda>0 .
$$
The constants $h,j$ account for translation. In this convention $b$ is minus angular coefficient divided by dilation coefficient. The identities of [the area argument](PeriodicAreaMode.md) imply
$$
 F\perp S,C,Q,\qquad \Lambda<400,\qquad \|F\|<75.3 .
$$
Indeed the cyclic stress identity $W'=FN$ gives both translation orthogonalities. Taking the inner product with $Jx$ and integrating gives the torque identity for this choice of origin. Thus $H-Y$ is the orthogonal projection of $H$ onto the span of $S,C,Q$.

## Bounds for the reference fields

A star refers to the Euler reference with angle $\psi$. Thus $T_*=(C_*,S_*)$, $x_*=(\xi,-\psi'/\lambda)$ and $Q_*=(\xi^2/2+C_*/\lambda)'$. The [returning arc](ReturningAngleModes.md) and [area](PeriodicAreaMode.md) estimates give
$$
 \|C_*\|=1/\sqrt3,\quad \|S_*\|=\sqrt{2/3},\quad
 \|C_{*,[2]}\|>0.563,\quad \|x_*\|_\infty<0.423,\quad \|\xi\|_\infty<0.154 .
$$
Here $C_*$ has only even cosines, $S_*$ only odd cosines, $Q_*$ only even sines and $H_*$ only odd sines. In particular these four functions are mutually orthogonal. The second harmonic of $Q_*$ has norm greater than $0.154$. In fact $\xi_{[2]}^2$ has no second harmonic and
$$
 \|\xi^2-\xi_{[2]}^2\|
 \le (0.154+0.130)0.0102,\qquad
 \|Q_{*,[2]}\|\ge 2\pi(0.563)/21.56-\pi(0.284)0.0102>0.154 .
$$
Also $\|H_*\|^2=\|x_*\|^2-\|Q_*\|^2\le1/(12\pi^2)+28.11/21.5^2-0.154^2<0.215^2$.

From $\|T-T_*\|<0.071$ and $\|x-x_*\|\le\|T-T_*\|/\pi$ we get
$$
 \|H-H_*\|,\ \|Q-Q_*\|<0.071(1/\pi+0.423)<0.053.
$$
For $Z=hS+jC+bQ$ put $Z_*=hS_*+jC_*+bQ_*$. Cauchy–Schwarz gives
$$
 \|Z-Z_*\|\le0.37\|Z_*\|,
 \qquad
 (0.071/0.577)^2+(0.053/0.154)^2<0.37^2 .
$$
Consequently $|\langle H_*,Z\rangle|\le0.37\|H_*\|\|Z\|$, by comparing $Z$ to its projection onto the reference span. For clarity, the distance from $Z$ to the reference span divided by $\|Z\|$ is at most the sine of the angle between $Z_*$ and $Z$. This sine is at most $\|Z_*-Z\|/\|Z_*\|$ by projecting $Z_*$ onto the line through $Z$. A zero vector is trivial. Since $Z=Y-H$ is the negative projection,
$$
 \|Z\|\le0.053+0.37(0.215),\qquad \|Z_*\|<0.211 .
$$
Test instead against $S_*/\|S_*\|$. Since $Y\perp S$, $\|Y\|\le\|H\|<0.268$ and $H_*\perp S_*$,
$$
 |h|\|S_*\|\le0.37(0.211)+0.053+0.268(0.071)/0.816,
 \qquad |h|<0.20 .                                                   \tag{1}
$$

## An estimate for two support coordinates together

Suppose $p=m'\ne0$. Put $w=p-p_{[2]}$, $W=\|w\|$, $u=w/W$. The [energy estimate](HalfShiftEnergy.md) gives $W>0$, $\|p_{[2]}\|\le0.79 W$ and
$$
                          -\langle F,u\rangle>65 W .                  \tag{2}
$$
Thus $\|p\|<1.275W$ and
$$
 \|m\|\le\frac{\sqrt{0.79^2+1/4}}{2\pi}W<0.150W,\qquad
 \|m\|_\infty\le\frac{\|p\|}{\sqrt{12}}<0.148 .
$$
The latter uses $\|p\|\le\|\theta'-\psi'\|<0.51$. Also $\|m\|<0.071$.

Let $\tau=(\cos q,\sin q)$, $T_A=\tau\cos m$ and $T_B=J\tau\sin m$. The two terms have zero means by closure and their opposite parities under the shift composed with reflection across the horizontal axis. Put $A=\mathcal A T_A=(X_1,X_2)$ and $B=\mathcal A(\tau\sin m)$. We have $x=A+JB$. Direct expansion gives
$$
 H_{\mathrm e}=\tau\cdot R,\qquad Q_{\mathrm o}=J\tau\cdot R,
 \qquad R=A\sin m-B\cos m .
$$
We claim
$$
             \sqrt{\|H_{\mathrm e}\|^2+\|Q_{\mathrm o}\|^2}
                    =\|R\|\le0.096 W .                               \tag{3}
$$

First $\|T_A-T_*\|<0.061$. Indeed $q-\psi$ contains only odd frequencies and its first harmonic has norm at most $0.051(0.51)$ by the full-period estimate. The rest has norm at most $0.51/(3\pi)$. Since $\cos m\ge0$,
$$
 |T_A-T_*|^2=(1-\cos m)^2+2\cos m[1-\cos(q-\psi)]
 \le m^4/4+(q-\psi)^2.
$$
In particular $\|A\|_\infty<0.459$, and by the separate even and odd bounds for $\mathcal A$,
$$
 \|X_1\|_\infty<0.172,\quad \|X_1\|<0.102,\qquad
 \|X_2\|_\infty<0.425 .
$$
Here $X_1$ has even frequencies and $X_2$ has odd frequencies. Use $0.154+0.061/\sqrt{12}$, $(1/\sqrt3+0.061)/(2\pi)$ and $8.45/21.5+0.061/2$, respectively.

The product rule yields
$$
 A m-\mathcal A(T_A m)=\langle A m\rangle+\mathcal A(Ap).
$$
The mean has only a horizontal component, of magnitude below $0.102(0.150)W$. Also $\|\mathcal A(X_1p)\|\le0.172(1.275)W/(2\pi)$. For the vertical component first estimate
$$
                         \|(X_2p)_{[1]}\|<0.214W .
$$
To see this let $a_j=\|p_{[j]}\|/W$ for even $j\ge2$ and $s_i=\|(T_A\cdot(0,1))_{[i]}\|$ for odd $i$. The product of two distinct real harmonics has norm equal to the product of their norms divided by $\sqrt2$ in each of the sum and difference frequencies. Hence the desired norm divided by $W$ is at most
$$
 \frac{1}{\sqrt2\pi}\left[s_1 a_2+
 \sum_{i\ge3,\ i\ {\rm odd}} s_i(a_{i-1}+a_{i+1})/i\right]
 \le \frac{0.878(0.79)+0.351\sqrt{1.79^2/9+4/25}}{\sqrt2\pi}<0.214 .
$$
Indeed $s_1\le\sqrt{2/3}+0.061$, the tail norm is at most $0.29+0.061$, and $\sum_{j\ge4}a_j^2=1$. For $i\ge5$ apply the triangle inequality for the two shifted sequences. All remaining frequencies of $X_2p$ are at least three. Thus
$$
 \|\mathcal A(X_2p)\|^2
 \le\frac{(0.425\cdot1.275)^2+8(0.214)^2}{9\pi^2}W^2 .
$$
The mean and two primitive terms are orthogonal. Finally $|\sin m-m\cos m|\le |m|^3/3$ by integration. Subtracting $\cos m[Am-\mathcal A(T_A m)]$ from $R$ costs at most
$$
 (0.459+1/\pi)(0.148)^2(0.150)W/3<0.001W .
$$
Combining these estimates in quadrature for the first three terms and adding the last error proves (3).

## Projecting the even equation

Let $\Pi$ be orthogonal projection onto the span of $C_{\mathrm e},Q_{\mathrm e}$. These vectors are linearly independent. Indeed
$$
 \|C_{\mathrm e}-C_*\|<0.061,\qquad
 \|Q_{\mathrm e}-Q_*\|<0.049 .
$$
The first follows from $T_A$. For the second use $Q_{\mathrm e}=A\cdot T_A+(JB)\cdot T_B$, so the error is at most
$$
 0.061(1/\pi+0.423)+0.071^2/\sqrt3<0.049 .
$$
For any real $\alpha,\beta$ write $L=\alpha C_{\mathrm e}+\beta Q_{\mathrm e}$ and $r^2=(0.563\alpha)^2+(0.154\beta)^2$. By the orthogonal second harmonics of the reference,
$$
 \|L_{[2]}\|\ge
 \left[1-\sqrt{(0.061/0.563)^2+(0.049/0.154)^2}\right]r
 >0.663\,r
$$
for $r>0$.

Take $L=\Pi u$, $s=\|L\|$ and $D=\sqrt{1-s^2}$. Since $\langle L,u\rangle=s^2$ and $u_{[2]}=0$, we have $\|L_{[2]}\|\le\|L-s^2u\|=sD$. Hence $r\le1.51sD$ and $D>0$, since $D=0$ would give $L=0$ despite $s=1$. Set $a=0.563|\alpha|/D$ and $c=0.154|\beta|/D$. Thus $a^2+c^2\le1.51^2s^2$.

In the even equation, the $jC+bQ$ terms pair to zero with $u-L$. On the complementary part the full translation and torque identities give
$$
 \langle F,L\rangle=-\langle F_{\mathrm o},\alpha C_{\mathrm o}+\beta Q_{\mathrm o}\rangle .
$$
Since $|C_{\mathrm o}|,|S_{\mathrm e}|\le|\sin m|$, (1) and (3) imply
$$
 \begin{aligned}
 |\langle F,u\rangle|
 &\le400D(\|H_{\mathrm e}\|+0.20\|m\|)
       +75.3(|\alpha|\|m\|+|\beta|\|Q_{\mathrm o}\|)\\
 &\le400DW\left(0.030+0.051a+0.096\sqrt{1+1.50c^2}\right)\\
 &\le400DW\left(0.030+0.105\sqrt{1+3.43s^2}\right).
 \end{aligned}
$$
The second inequality uses Cauchy–Schwarz on the pair in (3), with $(75.3/(400\cdot0.154))^2<1.50$. The third uses $0.096^2+0.051^2/1.50<0.105^2$. Since $(1-s^2)(1+3.43s^2)\le4.43^2/(4\cdot3.43)$, this is less than $63W$, contradicting (2).

We conclude $p=0$ and so $m=0$ by its mean. Now $T(t+1)$ is the horizontal reflection of $T(t)$ and the same holds for $x$ by its zero mean. The even-frequency parts of $F,H,S$ vanish. The independence of $C_{\mathrm e},Q_{\mathrm e}$ proved above uses only angular proximity and therefore still holds. It gives $j=b=0$, so the similarity center lies on this reflection axis. Indeed, a center $(r_1,r_2)$ in the centroid coordinates gives $h=-r_1-br_2$ and $j=r_2-br_1$. This proves the theorem. The [second reflection argument](OddFrequencyReflection.md) uses this conclusion to obtain an inflection at the center. See the [classification theorem](LeastNoncircle.md).
