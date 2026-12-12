# A signed-area constraint on the asymmetry of a similarity profile

Let a smooth closed immersed similarity profile of the free elastic flow have turning number zero and $U=L\int k^2\,ds\le36\pi$. As in the [full-period angle estimate](PeriodicAngleModes.md), use $t=2s/L$, normalized integrals $\langle f\rangle=\tfrac12\int_0^2 f(t)\,dt$, and the mean-zero angle $\theta$ with positive first cosine harmonic and vanishing first sine harmonic. Define
$$
 q(t)=\tfrac12(\theta(t)+\theta(-t)),\qquad
 m(t)=\tfrac12(\theta(t)-\theta(-t)),\qquad
 K=q',\qquad p=m'.
$$
Then
$$
             |\langle p,\sqrt2\cos(2\pi t)\rangle|\le\tfrac58\|p\|_2 .       \tag{1}
$$
Thus the sine term of frequency $2$ in the angle cannot by itself account for the asymmetry under $t\mapsto-t$. The estimate allows an arbitrary angular part of the similarity generator. It does not assume that the point at the selected phase is the similarity center or an inflection.

## The mean equation

Normalize the positive dilation coefficient to one, write $b$ for the angular coefficient, and put the similarity center at zero. With $d=L/2$, rescale the curve to $x(t)=X(dt)/d$ and set
$$
 \tau=x'=(\cos\theta,\sin\theta),\quad N=J\tau,\quad
 \kappa=\theta',\quad H=\det(x,\tau),\quad Q=x\cdot\tau,\qquad
 F=\kappa''+\kappa^3/2=d^4(H-bQ).
$$
Here $J$ is counterclockwise rotation by $\pi/2$. Since $\langle Q\rangle=0$ and $K$ is odd while $p$ is even,
$$
 d^4\langle H\rangle=\langle Vp\rangle,\qquad
 V=\tfrac32 K^2+\tfrac12 p^2 .                                      \tag{2}
$$

We also use the following size identities. From $H'=\kappa Q$, $Q'=1-\kappa H$ and $W'=FN$ with $W=\tfrac12\kappa^2\tau+\kappa' N$, integrate the derivatives of $H,Q,W\cdot x,W\cdot Jx$ over one period. This gives
$$
 \langle\kappa Q\rangle=0,\quad \langle\kappa H\rangle=1,\quad
 \langle FH\rangle=E/2,\quad \langle FQ\rangle=0,\qquad
 E=\langle\kappa^2\rangle\le9\pi .
$$
Consequently $\|F\|_2^2=d^4E/2$ and $\langle F\kappa\rangle=d^4$. Cauchy–Schwarz implies $d^4\le E^2/2<400$ and $\|F\|_2<75.3$.

## Uniform control of curvature and the potential

Let $\psi$ be the Euler reference from the [full-period estimate](PeriodicAngleModes.md), and $C=\cos\psi$. In the notation of the [returning arc lemma](ReturningAngleModes.md),
$$
 \psi''=-\lambda\sin\psi,\qquad \psi'^2=E_*+2\lambda C,\qquad
 28.1099<E_*<28.11,\qquad 21.5<\lambda<21.56 .
$$
Both bounds on $\lambda=E_*/(2(2m_*-1))$ follow from $0.826114765<m_*<0.826114767$. Thus $\|\psi'\|_\infty<8.45$ and $F_*=\psi'''+\psi'^3/2=E_*\psi'/2$ has norm below $75$.

Write $\epsilon=\kappa-\psi'$, $M=\|\epsilon\|_\infty$. The full-period estimate gives $\|\epsilon\|_2<0.51$, so
$$
 \|\epsilon''\|_2\le\|F\|_2+\|F_*\|_2+
             \tfrac32(8.45+M)^2\|\epsilon\|_2
 <151+0.765(8.45+M)^2 .
$$
The periodic function $\epsilon$ has mean zero. Integrating $(\epsilon^2)'$ in both directions from a zero to a maximum of $|\epsilon|$ gives $M^2\le 2\|\epsilon\|_2\|\epsilon'\|_2$ for our normalized integrals. Also $\|\epsilon'\|_2^2\le\|\epsilon\|_2\|\epsilon''\|_2$. Therefore
$$
 M^4<4(0.51)^3[151+0.765(8.45+M)^2],\qquad M<3.5 .
$$
Indeed at $M=3.5$ the right hand side is below $139$, and its ratio to $M^4$ is decreasing for $M>0$.

For $r=K-\psi'$ the even part of $\epsilon^2$ is $r^2+p^2$. With $V_*=\tfrac32\psi'^2$,
$$
 \|V-V_*\|_2
 \le3\|\psi'\|_\infty\|r\|_2+\tfrac32\|\epsilon^2\|_2
 <(3\cdot8.45+1.5\cdot3.5)0.51<15.61 .                            \tag{3}
$$

## Signed area and its leading term

Only the mean of $H$ is used here. This mean is unchanged by replacing $x$ by its zero-mean translate, since $\langle\tau\rangle=0$. Let $\mathcal A$ denote the zero-mean periodic primitive of a mean-zero function. It has $L^2$ operator norm $1/\pi$. Put $\tau_q=(\cos q,\sin q)$. The even and odd parts of $\tau$ are $\tau_q\cos m$ and $J\tau_q\sin m$, both of mean zero. Define
$$
 x_q=\mathcal A(\tau_q\cos m),\qquad
 G=(x_q\cdot\tau_q)\operatorname{sinc} m,\qquad
 \operatorname{sinc} z=\sin(z)/z,\quad \operatorname{sinc}0=1 .
$$
The two same-parity contributions to $\langle\det(\mathcal A\tau,\tau)\rangle$ vanish by oddness. The cross terms are equal by integration by parts. Hence
$$
 \langle H\rangle=2\langle\det(x_q,J\tau_q\sin m)\rangle
                 =2\langle Gm\rangle .                              \tag{4}
$$

For the reference set $\tau_*=(C,\sin\psi)$, $x_*=\mathcal A\tau_*=(\xi,-\psi'/\lambda)$ with $\xi=\mathcal A C$. Its tangent coordinate is
$$
 Q_*=x_*\cdot\tau_*=\xi C+C'/\lambda=
                  \left(\xi^2/2+C/\lambda\right)' .
$$
We record three bounds
$$
 \|\xi\|_\infty<0.154,\qquad \|x_*\|_\infty<0.423,\qquad
 \|\xi^2-\langle\xi^2\rangle\|_2<0.009 .                             \tag{5}
$$
Indeed $C=C_2 e_2+R$ with $e_j=\sqrt2\cos(j\pi t)$, $|C_2|\le1/\sqrt3$, $\|R\|_2<0.128$ and only even frequencies $j\ge4$ in $R$. Split $\xi=\xi_2+\xi_h$ accordingly. Then
$$
 \|\xi_2\|_\infty\le1/(\sqrt6\pi)<0.130,\quad
 \|\xi_h\|_\infty\le0.128\sqrt{1/12-1/(2\pi^2)}<0.024,\quad
 \|\xi_h\|_2\le0.128/(4\pi)<0.0102.
$$
The first two inequalities in (5) follow using $\|\psi'\|_\infty<8.45$. For the last, the centered square of a single sine of amplitude $A$ has norm $A^2/(2\sqrt2)$. Thus the norm in question is at most
$$
 0.130^2/(2\sqrt2)+(0.130+0.154)\cdot0.0102<0.009 .
$$

The full-period estimate gives $\|q-\psi\|_2^2+\|m\|_2^2<0.005$ and $\|m\|_\infty<0.222$. Orthogonal projection onto even functions gives $\|x_q-x_*\|_2\le\|\tau-\tau_*\|_2/\pi\le\sqrt{0.005}/\pi$. Using $|\operatorname{sinc} z|\le1$ and $|1-\operatorname{sinc} z|\le z^2/6$, we obtain
$$
 \begin{aligned}
 \|G-Q_*\|_2
 &\le \sqrt{0.005}/\pi+
    0.423\left(\|q-\psi\|_2+(0.222/6)\|m\|_2\right)\\
 &\le \sqrt{0.005}\left(1/\pi+0.423\sqrt{1+(0.222/6)^2}\right)<0.053 .
 \end{aligned}
$$
Substitution in (4) and integration by parts yield
$$
 \left|\langle H\rangle+
       \left\langle(\xi^2+2C/\lambda)p\right\rangle\right|
              \le0.106\|m\|_2 .                                     \tag{6}
$$

## Opposite signs at large projection

Assume $p\ne0$, put $u=p/\|p\|_2$ and $a=|\langle u,e_2\rangle|$. The phase condition removes the first sine mode of $m$, so $u$ has only cosine modes $j\ge2$. Hence
$$
 \|m\|_2/\|p\|_2\le g(a)=\pi^{-1}\sqrt{a^2/4+(1-a^2)/9}.
$$
Since $|C_2|>0.563$ by the returning arc lemma,
$$
 |\langle C,u\rangle|\ge f(a)=0.563a-0.128\sqrt{1-a^2}.
$$
If $a\ge5/8$, then $f(a)\ge f(5/8)>0.251$. Since $V_*=\tfrac32E_*+3\lambda C$, (3) gives
$$
 |\langle V,u\rangle-3\lambda\langle C,u\rangle|
 <15.61<3\cdot21.5\cdot0.251.
$$
Thus $\langle V,u\rangle$ has the sign of $\langle C,u\rangle$. On the other hand (5), (6) imply
$$
 \left|\frac{\langle H\rangle}{\|p\|_2}+\frac2\lambda\langle C,u\rangle\right|
 \le0.009+0.106g(a)<\frac{2f(a)}{21.56}.
$$
For the strict bound at $a=5/8$ use $g(5/8)<0.130$ and $f(5/8)>0.251$. It persists up to $a=1$ because $f'(a)\ge0.563$ and $g'(a)\le1/(2\pi)$ in the interior. This forces the opposite sign for $\langle H\rangle$, contradicting (2). Therefore $a<5/8$ whenever $p\ne0$, proving (1).
