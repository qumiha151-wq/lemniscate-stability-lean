# A turn interval suffices for a centered returning arc

> For closed profiles the [endpoint test](../Endpoint/README.md) proves this conclusion in Lean on a slightly wider turn window. It also deduces the curvature sign from the absolute turn.

Consider a pure planar expander with dilation coefficient one, starting at the origin at a simple curvature zero and returning there at another simple curvature zero. Assume $k\ge0$ on the arc, permitting interior contacts with zero. Let $T$ denote its total turn. If
$$
                  5/12\le z=(\pi/T)^2\le 53/100 ,
$$
then the arc is a Bernoulli leaf. This argument uses neither a bending-energy cap nor a bound on arclength. The final step uses [the half-arc contraction](HalfArcContraction.md).

## The angular system

Use arclength $u$, turn $\theta$, unit tangent $T_{\rm tan}$, left normal $N$ and $Q=X\cdot T_{\rm tan}$. Put $F=k_{uu}+k^3/2=-X\cdot N$ and $E=k^2/2$. Then $F_u=kQ$ and $Q_u=1-kF$. In this proof primes denote derivatives in $\theta$. In particular
$$
 E'=k_u,\qquad F'=Q,\qquad E''+E=F/k,\qquad F''+F=1/k .
$$
All the following angular integrals are over $[0,T]$. Any interior curvature zero has $k_u=0$, and $F\ne0$ there by uniqueness of the straight-line solution. Hence such a zero is quadratic. There are finitely many by compactness and isolation, including the simple endpoints. The function $\theta$ is strictly increasing and at an interior contact $k$ is comparable to $|\theta-\theta_0|^{2/3}$. At a simple endpoint the corresponding exponent is $1/2$. Thus $1/k$ is integrable and both angular first derivatives are continuous and absolutely continuous on the full interval, by the equations and matching traces. This justifies the Green formulas and integrations by parts across contacts.

Write $B=\int k\,d\theta$ and $d=\int k^{-1}d\theta$, respectively the arclength integral of $k^2$ and the arclength of the arc. Since $Q$ vanishes at both ends, $\int kF\,du=d$. The derivative in arclength of $[(k^2/2)T_{\rm tan}+k_uN]\cdot X$ equals $k^2/2-F^2$. Hence $\int F^2\,du=B/2$ and
$$
                              d\le B/\sqrt2.                          \tag{1}
$$

## Reference functions and residuals

Set $\Omega=1/\sqrt z$, $x=\theta/\Omega$, $s=\sin x$ and $t=\sqrt s$. Introduce
$$
 \begin{gathered}
 b=\frac4{3z},\qquad a=3-b,\qquad l=\frac{a}{1-z},\\
 A_1=\sqrt{(5/3+a/5)/2},\qquad A=\frac{A_1}{1-z},\\
 E_*=A s,\qquad K=\sqrt{2As},\qquad
 F_*=(b s^{3/2}+l s)/\sqrt{2A},\qquad \rho=F_*/K .
 \end{gathered}
$$
Here $-1/5\le a\le77/159<97/200$. In particular $b(1-z)=5/3-a$ and $2A^2(1-z)=b+6l/5$. Differentiation gives
$$
 r_1=E_*''+E_*-F_*/K=\frac l{2A}(6t^2/5-t),\qquad
 r_2=K(F_*''+F_*)-1=a t^3(1-t).
$$
We will use
$$
 |\rho|\le\frac{5}{6A_1},\qquad |r_2|\le\frac{27}{256}|a|,\qquad
 |r_1-\rho r_2/2|\le\frac{11}{100A_1}|a|.                          \tag{2}
$$
Indeed $A_1\rho=t[(5/3-a)t+a]/2$, proving the first bound. The last estimate reduces to
$$
 \left|6t^2/5-t-\tfrac12[(5/3-a)t+a]t^4(1-t)\right|\le11/50 .
$$
For the upper bound, the first two terms sum to at most $1/5$, the bracket is at least $-1/5$, and $t^4(1-t)\le 1/10$. For the lower bound use $[(5/3-a)t+a]/2\le 7t/12+1/4$. With $v=t-1/2$ we have
$$
 \begin{aligned}
 &19200\,[11/50+6t^2/5-t-(7t/12+1/4)t^4(1-t)]\\
 &=59+1540v+18340v^2+2400v^3+21200v^4+27200v^5+11200v^6\\
 &\ge 59+1540v+17140v^2>0 .
 \end{aligned}
$$
Here $|v|\le1/2$ and the last quadratic has negative discriminant.

## The determinant estimate

Write $U=E-E_*$, $V=F-F_*$, $q=U''+U$, $c=2/(kK(k+K))$. Then
$$
 V=k(q+r_1)+\frac{2\rho}{k+K}U,\qquad
 V''+V=-cU-r_2/K .
$$
The determinant $V U'-U V'$ vanishes at both ends. Integration of its derivative gives
$$
        \int\left[kq^2+kr_1 q+\frac{2\rho}{k+K}Uq+cU^2+r_2 U/K\right]\,d\theta=0.
$$
The terms are integrable, in particular $kq^2=O(1+1/k)$ near an interior contact and $U=O(s)$ at the endpoints. Completing the square in $U$ gives
$$
 \int k\left[\left(1-\frac{\rho^2 K}{2(k+K)}\right)q^2+
       (r_1-\rho r_2/2)q\right]d\theta
       \le\frac18\int k(1+k/K)r_2^2\,d\theta.
$$
Define $M=\sup_{0<\theta<T}|U|/(A s)$, finite by the simple endpoint expansions. Then $k/K\le\sqrt{1+M}\le1+M/2$. If $a=0$, (2) gives $q=0$ almost everywhere and $U=0$ by Dirichlet uniqueness since $\sin T\ne0$. This is already the Bernoulli case. Otherwise put
$$
 Y=\frac1{|a|}\sqrt{\frac{\int kq^2\,d\theta}{B}},\quad
 \gamma=1-\frac{25}{72A_1^2},\quad h=\frac{11}{100 A_1}.
$$
By Cauchy–Schwarz and (2),
$$
       \gamma Y^2\le hY+\frac18\left(\frac{27}{256}\right)^2(2+M/2).     \tag{3}
$$

## A gain in the Dirichlet estimate

The Dirichlet kernel for $U''+U=q$ is
$$
 G(\theta,\tau)=-\frac{\sin(\min(\theta,\tau))\,\sin(T-\max(\theta,\tau))}{\sin T}.
$$
Here $|\sin T|\ge 23/25$ since $|T-3\pi/2|<2/5$, using $\pi<22/7$ and the given bounds on $z$. If $0<\theta\le T/2$, the first factor in the numerator has absolute value at most $\Omega s$. For $\theta\le\pi/2$ use $\sin\theta\le\Omega\sin(\theta/\Omega)$, and for larger $\theta$ use $\Omega\sin(\pi/(2\Omega))\ge1$. For $\tau\ge T/2$ the other factor is exactly $\sin(T-\tau)$. As $k\le\sqrt{1+M}K$, we obtain
$$
 \begin{aligned}
 \frac{|\sin T|^2}{\Omega^2 s^2}
 \int\frac{|G(\theta,\tau)|^2}{k(\tau)}\,d\tau
 &\le d-\int_{T-1}^{T}\frac{\cos^2(T-\tau)}{k(\tau)}\,d\tau\\
 &\le d-\frac{8}{5\sqrt{1+M}}\sqrt{\frac{\Omega}{2A}} .
 \end{aligned}
$$
For the second inequality put $w=T-\tau$, use $\cos^2 w\ge1-w^2$ and integrate $(1-w^2)/\sqrt w$ from zero to one. For the other half of the arc reflect both arguments of $G$ and take the corresponding interval near zero.

By Cauchy–Schwarz, $B\le B_*\sqrt{1+M}$ with $B_*=\Omega\sqrt{4\pi A}$, since $\int_0^\pi\sqrt{\sin x}\,dx\le\sqrt{2\pi}$. Combining the Green estimate and (1) in $U=\int Gq$ gives
$$
 M\le C Y\sqrt{1+M-\delta},\quad
 C=\frac{|a|\Omega^2\sqrt{4\pi}}{2^{1/4}\sqrt A\,(23/25)},\qquad
 \delta=\frac{4}{5\sqrt\pi A\sqrt\Omega}.
$$
In this substitution the quadratic $B^2/\sqrt2-B(8/5)\sqrt{\Omega/(2A)}/\sqrt{1+M}$ is nonnegative at the actual $B>0$, so increasing $B$ up to its upper bound is legitimate. The estimates $A<2.01$, $\sqrt\Omega<1.25$, $\sqrt\pi<1.78$ give $\delta>17/100$. Thus
$$
                         M\le C Y\sqrt{83/100+M}.                      \tag{4}
$$

## Closing the bounds

The following rational bounds suffice.

| Parameter | Lower bound for $\gamma$ | Upper bound for $h$ | Upper bound for $C$ | Conclusion |
|---|---:|---:|---:|---:|
| $-1/5\le a\le1/3$ | $0.573$ | $0.122$ | $1.61$ | $M<0.45$ |
| $1/3\le a\le97/200$ | $0.599$ | $0.1182$ | $2.10$ | $M<0.55$ |

The bounds for $\gamma,h$ follow at the left endpoints. For $C$ use
$$
 C^2=\frac{3\pi}{4\sqrt2(23/25)^2}\,
       \frac{a^2(3-a)(5-3a)}{A_1}.
$$
The last ratio decreases on $[-1/5,0]$ and increases on $(0,97/200]$. On the positive interval its logarithmic derivative is $2/a-1/(3-a)-3/(5-3a)-1/(20A_1^2)>0$. Evaluation at $-1/5,1/3,97/200$ using $\pi<22/7$ and $\sqrt2>1.414$ yields the table.

To verify the last column let $m_0$ be its proposed upper bound and suppose $M\ge m_0$. By (4), $Y>0$ and
$$
 \frac1Y\le C\frac{\sqrt{83/100+M}}{M}.
$$
After division of (3) by $Y^2$ and substitution, the two upper bounds on its right are decreasing in $M>0$, since both $\sqrt{83/100+M}/M$ and $(2+M/2)(83/100+M)/M^2$ are decreasing. At $m_0$ they sum to less than $0.55$ in the first row and less than $0.595$ in the second, contradicting the lower bounds for $\gamma$.

The parameter $\mu=1/z-9/4$ lies in $[-1/2,3/20]$. With the reference $A_0$ of the half-arc contraction,
$$
       \frac{E}{A_0s}\ge(1-M)\sqrt{\frac{5/3+a/5}{5/3-a}}>\frac12
$$
in both rows, using the left endpoints of the respective parameter intervals in the square root. In particular no interior contact occurs. The half-arc contraction now gives $T=3\pi/2$ and identifies the physical arc as a Bernoulli leaf.
