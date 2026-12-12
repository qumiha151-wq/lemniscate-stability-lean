# High-frequency energy under the half-period shift

Use the same hypotheses, normalization and Euler reference as in [the signed-area estimate](PeriodicAreaMode.md). Now split the tangent angle by the half-period shift,
$$
 m(t)=\tfrac12(\theta(t)+\theta(t+1)),\quad
 q(t)=\tfrac12(\theta(t)-\theta(t+1)),\qquad
 p=m',\quad K=q',\quad V=\tfrac32 K^2+\tfrac12 p^2 .
$$
Thus $m,p$ have even frequencies and $q,K$ have odd frequencies. The orthonormal real basis consists of $e_j=\sqrt2\cos(j\pi t)$, $s_j=\sqrt2\sin(j\pi t)$ and $1$, using normalized integration $\langle f\rangle=\tfrac12\int_0^2 f$. The subscript $[j]$ denotes projection onto both modes of frequency $j$.

**Claim.** Suppose $p\ne0$. Then $w=p-p_{[2]}$ is nonzero. Put
$$
 u=w/\|w\|_2,\qquad l=p_{[2]}/\|w\|_2,\qquad
 g^2=\sum_{j\ge6}\frac{j^2-16}{20}\|u_{[j]}\|_2^2,\qquad g\ge0.
$$
We have $\|l\|_2\le0.79$ and
$$
 \|u'\|_2^2-\langle Vu(u+l)\rangle
 \ge78.28-80.11g+123.8g^2>65.3.                                      \tag{1}
$$
For the similarity equation $F=\kappa''+\kappa^3/2=d^4(H-bQ)$ its even-frequency part is $p''+Vp$. Consequently (1) forces $-d^4\langle u,H-bQ\rangle>65.3\|w\|_2$. This estimate concerns the left side of the profile equation. It does not on its own prove half-period symmetry.

## The two coefficients at frequency two

The signed-area identity and its error estimate extend to this decomposition. First, odd frequencies have zero mean, so $\langle K^3\rangle=\langle Kp^2\rangle=0$, and (2) of the signed-area proof still holds. Since $\psi'$ has only odd frequencies, the estimate for the potential difference is unchanged. In the area formula let
$$
 T_A=\tau_q\cos m,\qquad T_B=J\tau_q\sin m,\qquad
 \tau_q=(\cos q,\sin q),\quad D=\mathrm{diag}(1,-1).
$$
Now $T_A(t+1)=D T_A(t)$ and $T_B(t+1)=-D T_B(t)$. These are the two orthogonal projections of $\tau$ for the involution $v(t)\mapsto Dv(t+1)$. Each has zero mean by closure. The periodic zero-mean primitive $\mathcal A$ commutes with this involution. Hence $\det(\mathcal A T_A,T_A)$ and $\det(\mathcal A T_B,T_B)$ change sign under the shift. The cross terms are equal after integration by parts. This gives the same area identity (4) and error estimate (6) in the signed-area proof. We now estimate both coefficients at frequency $2$, including the sine coefficient in the bound for $\|m\|_2$.

For the sine coefficient use closure $\langle\cos q\sin m\rangle=0$. Averaging $\cos(q+\rho m)$ over $-1\le\rho\le1$ as in the [returning arc lemma](ReturningAngleModes.md), and using the [full-period estimate](PeriodicAngleModes.md), gives
$$
 |\langle C,m\rangle|\le\|m\|_2
      \sqrt{\|q-\psi\|_2^2+\|m\|_2^2/3}\le0.071\|m\|_2.
$$
Write $C=C_2 e_2+R$ with $|C_2|>0.563$ and $\|R\|_2<0.128$. The tail of $m$ beyond frequency $2$ has norm at most $\|w\|_2/(4\pi)$. Multiplying by $2\pi$ gives
$$
 0.563|\langle p,s_2\rangle|
 \le0.064\|w\|_2+0.071\sqrt{\|p\|_2^2-0.75\|w\|_2^2}
 \le\sqrt{0.064^2/0.75+0.071^2}\,\|p\|_2 .
$$
Therefore $|\langle p,s_2\rangle|<0.183\|p\|_2$.

### Sharpening the cosine constraint

We improve the potential estimate in the signed-area proof. For $\epsilon=\kappa-\psi'$ and $M=\|\epsilon\|_\infty$ the identities for $F$ give
$$
 \|F-E_*\kappa/2\|_2^2=d^4(E/2-E_*)+E E_*^2/4\le E E_*^2/4 .
$$
Since $F_*=E_*\psi'/2$, we have $\|F-F_*\|_2\le E_*(\sqrt E+0.51)/2<82$ and hence $\|\epsilon''\|_2<82+0.765(8.45+M)^2$. For any $\rho>0$, Cauchy–Schwarz on the Fourier series, using zero mean, gives
$$
 M^2\le(\|\epsilon\|_2^2+\rho^{-4}\|\epsilon''\|_2^2)
        \sum_{j\ge1}\frac{2}{1+(j\pi/\rho)^4}
 \le(\|\epsilon\|_2^2+\rho^{-4}\|\epsilon''\|_2^2)\frac{\rho}{\sqrt2}.
$$
The last inequality bounds the decreasing sum by the integral from zero to infinity, using $\int_0^\infty (1+x^4)^{-1}dx=\pi/(2\sqrt2)$ by partial fractions. For $\epsilon\ne0$ take $\rho^4=3\|\epsilon''\|_2^2/\|\epsilon\|_2^2$. This yields
$$
 M^4\le\frac8{3\sqrt3}\|\epsilon\|_2^3\|\epsilon''\|_2,\qquad M<2.46 .
$$
Indeed the substituted upper bound at $2.46$ is below $36$ and the ratio to $M^4$ decreases. Thus with $V_*=\tfrac32\psi'^2$ we now have $\|V-V_*\|_2<(3\cdot8.45+1.5\cdot2.46)0.51<14.82$.

Put $a=|\langle p,e_2\rangle|/\|p\|_2$. Suppose $a\ge0.592$. As in the area proof,
$$
 |\langle C,p\rangle|/\|p\|_2\ge f(a)=0.563a-0.128\sqrt{1-a^2}
 \ge f(0.592)>0.230.
$$
Thus $\langle V,p\rangle$ has the sign of $\langle C,p\rangle$ since $3\cdot21.5\cdot0.230>14.82$. Two refinements of the area bound apply. The square of $\xi_2$ in that proof has only frequency $4$ besides the mean, so
$$
 |\langle \xi^2,p\rangle|/\|p\|_2\le
 0.006\sqrt{1-a^2}+0.0029<0.008,
$$
using $0.130^2/(2\sqrt2)<0.006$ and $(0.130+0.154)0.0102<0.0029$. The sine estimate above and absence of frequency $3$ give
$$
 \|m\|_2/\|p\|_2\le G(a)=
 \pi^{-1}\sqrt{a^2/4+(1-a^2)/16+3(0.183)^2/16}.
$$
Now $0.008+0.106G(a)<2f(a)/21.56$ since $G(0.592)<0.117$ and $G'\le1/(2\pi)$, $f'\ge0.563$ on the interior. By (6) of the area proof, $\langle H\rangle$ has the opposite sign to $\langle C,p\rangle$, a contradiction. Consequently $a<0.592$ and
$$
 w\ne0,\qquad A=\|l\|_2\le
 \sqrt{\frac{0.592^2+0.183^2}{1-0.592^2-0.183^2}}<0.79 .
$$

## Two bounds on Euler coefficients

We will use
$$
 \|C_{\ge6}\|_2<0.030,\qquad \|C_{\ge8}\|_2<0.010 .                    \tag{2}
$$
Here $C_{\ge j}$ denotes the projection to all frequencies at least $j$. From the reference identities, $C''=\lambda(1-3C^2)-E_* C$ and $\|C'\|_2^2=8E_*/15$. By Cauchy–Schwarz on the cosine series,
$$
 \|R\|_\infty\le
 \sqrt{8E_*/15-4\pi^2 C_2^2}\sqrt{1/12-1/(2\pi^2)}<0.285,
 \qquad\|R^2\|_2<0.0365 .
$$
For $j=6,8$, projection of the differential equation gives
$$
 \|C_{\ge j}\|_2
 \le\frac{3\lambda}{j^2\pi^2-E_*}\|(C^2)_{\ge j}\|_2 .
$$
The term $C_2^2 e_2^2$ vanishes in both projections. Multiplication by $e_2$ shifts frequencies by $\pm2$, each with coefficient $1/\sqrt2$ on the tail. Using $\sqrt2|C_2|\le\sqrt{2/3}<0.817$, we obtain for $a=\|C_{\ge6}\|_2$, $b_8=\|C_{\ge8}\|_2$
$$
 a\le0.198(0.817(0.128+b_8)+0.0365),\qquad
 b_8\le0.108(2\cdot0.817a+0.0365).
$$
Substitution gives (2).

## Estimates for a high-frequency tail

Split $u=v+h$ with $v=u_{[4]}$, $h=u_{\ge6}$, and set $z=\|h\|_2\le g$. Then $\|v\|_2^2=1-z^2$. For even $j\ge6$ write
$$
 b_j=\sqrt{20/(j^2-16)},\qquad y_j=\|h_{[j]}\|_2/b_j,
 \qquad\sum y_j^2=g^2 .
$$
Throughout this section sums run over those even indices. Since $\sum 1/(j^2-16)=25/192$ by telescoping,
$$
 \|h\|_\infty\le\sqrt{2\sum b_j^2}\,g<2.284g
$$
for $g>0$, with zero tail at $g=0$. For a cosine of arbitrary phase and frequency $k=2,4,6,8$ we have
$$
 |\langle h^2\cos(k\pi t+\alpha)\rangle|\le d_k g^2,\qquad
 (d_2,d_4,d_6,d_8)=(0.39,0.31,0.26,0.22).                         \tag{3}
$$
Indeed the frequencies occurring here are all below the least sum $6+6$. The absolute value is therefore at most $\sum b_j b_{j+k}y_j y_{j+k}$. Cauchy–Schwarz bounds this by
$$
 (\sum b_j^2b_{j+k}^2)^{1/2}(\sum y_j^2 y_{j+k}^2)^{1/2}.
$$
In each chain of indices linked by steps of $k$ put alternate indices into two classes. The second sum is bounded by the product of the class sums of $y_j^2$, hence by $g^4/4$. For the first sum the terms up to $j=24$ and the remaining bound $441/(6\cdot24^3)$ give respectively upper bounds $0.599,0.367,0.254,0.188$, all less than $4d_k^2$. The remainder uses $b_j^2\le21/j^2$ for $j\ge26$ and the integral bound for a decreasing function with step two.

## Pairing with the reference potential

Set $P=u^2+ul-1$, which has zero mean. We claim
$$
                      \langle CP\rangle\le0.347+0.92g+0.445g^2 .      \tag{4}
$$
For products of two distinct real harmonics of norms $r,s$, each of the sum and difference frequencies has norm $rs/\sqrt2$. Therefore (2) gives
$$
 \begin{aligned}
 |\langle Cv^2\rangle| &\le0.010/\sqrt2,\\
 |\langle Cvl\rangle| &\le (1/\sqrt3+0.030)A/\sqrt2,\\
 2|\langle Cvh\rangle| &\le \sqrt2(1/\sqrt3+0.010)g,\\
 |\langle Clh\rangle| &\le (0.128+0.030)Ag/\sqrt2 .
 \end{aligned}
$$
For the last two estimates project $Cv$ and $Cl$ to frequencies $\ge6$. The shifted tails for $Cv$ start at indices $2$ and $10$, and for $Cl$ at indices $4$ and $8$. Finally (2), (3) imply
$$
 |\langle Ch^2\rangle|
 \le\left(\sqrt{2/3}\,d_2+\sqrt2\cdot0.128\,d_4+
               0.030\cdot2.284\right)g^2 .
$$
Adding proves (4).

## Controlling the perturbation

We show
$$
 \|P\|_2^2
 \le1.125+2.79g+7.60g^2+12.75g^3+6.75g^4
 \le(1.062+1.32g+3.30g^2)^2 .                                      \tag{5}
$$
Expand $\langle u^4+2u^3l+u^2l^2\rangle-1$ in powers of $h$.

* The constant part is $\tfrac32(1-z^2)^2+(1-z^2)A^2-1$, since $v^3 l$ has zero integral.
* The term linear in $h$ pairs it with $4v^3+6v^2l+2vl^2$. Its components at frequencies $12,6,10,8$ have norms at most $2,3A,3A,A^2$ respectively, with no other contribution above $4$. By Cauchy–Schwarz the term is at most
$$
 (4b_{12}^2+9A^2(b_6^2+b_{10}^2)+A^4 b_8^2)^{1/2}g\le2.79g .
$$
* The quadratic term pairs $h^2$ with $6v^2+6vl+l^2$. The mean contribution is at most $(6+A^2)z^2$. For the other terms (3) gives the bound $(6d_8+6A(d_2+d_6)+A^2d_4)g^2$. Combining with the constant part gives at most $1.125+7.60g^2+1.5g^4$.
* The cubic contribution is bounded by $\|(4v+2l)h\|_2\|h^2\|_2$. Its bound from (3) is
$$
 \sqrt{16(1+d_8)+16A(d_2+d_6)+4A^2(1+d_4)}\cdot2.284g^3
 \le12.75g^3 .
$$
* The last term $\langle h^4\rangle$ is at most $2.284^2 g^4$.

This gives the first bound in (5). For the second, subtract the quartic from the square. Its constant and linear terms are positive and the remaining terms are $g^2$ times a quadratic with positive leading coefficient and negative discriminant.

## The energy gap

As in the area estimate put $r=K-\psi'$, so $\|r\|_2^2+\|p\|_2^2<0.51^2$. We have
$$
 V=\tfrac32 E_*+3\lambda C+3\psi' r+\tfrac32r^2+\tfrac12 p^2,\qquad
 \langle V\rangle\le\tfrac32 E<42.42 .
$$
Since $u(u+l)=1+P$, equations (4) and (5) give
$$
 \begin{aligned}
 \langle Vu(u+l)\rangle
 &\le42.42+64.68(0.347+0.92g+0.445g^2)\\
 &\quad+12.93(1.062+1.32g+3.30g^2)\\
 &\quad+0.391\big[(1.415+2.284g)(2.535+2.284g)-1\big] .
 \end{aligned}
$$
Indeed $3\|\psi'\|_\infty\|r\|_2\le3\cdot8.45\cdot0.51<12.93$. The last line uses the upper bound for $P$ from $\|v\|_\infty\le\sqrt2$, $\|l\|_\infty\le0.79\sqrt2$ and the bound on $h$, since $3r^2/2+p^2/2$ is nonnegative. Subtracting from $\|u'\|_2^2=16\pi^2+20\pi^2g^2\ge157.9+197.3g^2$ proves (1).
