# Entering the curvature ball from the bending bound

Let a smooth closed immersed plane curve have turning number zero and
$$
                   U=L\int k^2\,ds\le 4\pi^2+74 .
$$
Use $x=2\pi s/L$ and normalized Lebesgue measure on the $2\pi$ period. Take a mean-zero real tangent angle $\theta$, shift the origin to make its first harmonic a positive multiple of $\cos x$, and let $K=B_x$ be the similarly phased Bernoulli curvature. Then
$$
               \|\theta_x-K\|_2^2<0.324^2<0.325^2 .              \tag{1}
$$

## Reference data

Set $t=x/\pi$, let primes denote $t$ derivatives, and use the mean $\langle f\rangle=\tfrac12\int_0^2 f(t)\,dt$ in all norms. Use $e_j=\sqrt2\cos(j\pi t)$ and $s_j=\sqrt2\sin(j\pi t)$ for $j\ge1$. The Euler reference $\psi$ in [the periodic estimate](../../../SolitonClassification/Research/BernoulliComparison/PeriodicAngleModes.md) obeys
$$
  \psi''=-\lambda S,\quad S=\sin\psi,\quad C=\cos\psi,\quad
  \psi'^2=E_*+2\lambda C,\quad \langle C\rangle=\langle S\rangle=0 .
$$
The [Euler constants](../../../SolitonClassification/Research/BernoulliComparison/EulerConstants.md) and [reference moments](../../../SolitonClassification/Research/BernoulliComparison/ReturningAngleModes.md) give
$$
 \begin{gathered}
 28.1099<E_*<28.11,\qquad21.5<\lambda<21.56,\\
 |S_1|>0.763,\quad\|S-S_1e_1\|_2<0.29,\quad
 -1/\sqrt3\le C_2<-0.563,\quad\|C-C_2e_2\|_2<0.128,\quad
 \|C'\|_2^2=8E_*/15 .
 \end{gathered}                                                       \tag{2}
$$
Here $S,C$ have only odd and even cosine frequencies respectively, with coefficients denoted by subscripts. The sign of $C_2$ follows from the increase of $C$ on $[0,1/2]$. These estimates concern the reference alone. We derive the necessary proximity estimates for the stated cap below.

## Proximity from closure

For $u=\theta(\pi\,\cdot)$ we have $\|u'\|_2^2=U/4\le\pi^2+18.5<E_*+0.26$. For either $v=u,\psi$, closure and $\cos y\ge\pi/4-y^2/\pi$ give $\|v\|_2^2\ge\pi^2/4$. The pointwise bound follows by minimizing $\cos y+y^2/\pi$, whose minimum on the positive half-line occurs at $\pi/2$. The squared norm beyond frequency $1$ is at most $((\pi^2+18.5)/\pi^2-\pi^2/4)/3$ for $u$, with denominator $8$ for $\psi$ by frequency parity. Thus the two tail norms are below $0.369$ and $0.226$ and both first harmonic norms belong to $(1.526,1.696)$. In particular the stated phase choice is possible.

Put $\eta=u-\psi$, $X=\|\eta\|_2^2$, $p=\eta'$, $P=\|p\|_2$. Phase alignment gives $X<0.170^2+(0.369+0.226)^2<0.40$. Write $h=|\langle\eta,e_1\rangle|$ and let $b$ be the norm on the odd frequencies at least $3$. The first sine mode vanishes. Cosine closure, Taylor's inequality and integration by parts give
$$
 |\langle S\eta\rangle|\le X/2,\quad h\le0.381b+0.656X,\qquad
 P^2=\|u'\|_2^2-E_*-2\lambda\langle S\eta\rangle\le0.26+21.56X .
$$
By the spectral gaps,
$$
 P^2\ge\pi^2(4X-3h^2+5b^2)\ge 4\pi^2 X-13.97X^2
$$
since $3h^2-5b^2\le15(0.656)^2X^2/(5-3(0.381)^2)$. The convex polynomial $0.26-(4\pi^2-21.56)X+13.97X^2$ is negative at $0.0148$ and $0.40$. Hence
$$
 X<0.0148,\quad P<0.762,\quad P^2\ge39.27X,\quad
 h\le (0.381/(3\pi)+0.656\sqrt{0.0148/39.27})P\le0.054 P .
$$
Fourier Cauchy–Schwarz on frequencies at least two gives $\|\eta\|_\infty\le\sqrt2h+\sqrt{1/3-2/\pi^2}\,P\le0.439 P$.

We use the quadratic bound
$$
           \lambda\langle C z^2\rangle\le0.263\|z'\|_2^2               \tag{3}
$$
for every real mean-zero $z$ with vanishing first sine mode. For clarity, on the even frequencies of norms $A$ at $2$ and $T$ above $2$, the integral without $\lambda$ is at most $0.091A^2+1.2AT+T^2$. On odd frequencies of norms $a,d,v$ at $1,3,\ge5$ respectively, it is at most
$$
 -0.398a^2+1.2a\sqrt{d^2+v^2}+0.091d^2+1.2dv+v^2 .
$$
Indeed the diagonal coefficients at $2,3$ are bounded by $0.128/\sqrt2$, and at $1$ we use $C_2/\sqrt2$. The cost of shifting a single harmonic to higher frequencies by multiplication by $C$ is at most $1/\sqrt6+\sqrt2\cdot0.128<0.6$ times its norm. The even upper bound times $21.56$ is at most $0.263\pi^2(4A^2+16T^2)$ by the positive determinant of the difference. For odd frequencies absorb the first mixed term by $0.518a^2+0.696(d^2+v^2)$. As $(1.08-0.091-0.696)(3-1-0.696)>0.6^2$, the result is at most $0.12(a^2+9d^2+25v^2)$ before multiplying by $\lambda$. This proves (3) by parity.

Retaining the quadratic term in cosine closure now gives
$$
 P^2-\lambda\langle C\eta^2\rangle
 \le 0.26+\frac{\lambda}3\|\eta\|_\infty X
 \le 0.26+\frac{21.56\cdot0.439}{3\cdot39.27}P^3 .
$$
With $P<0.762$ and (3) the last inequality yields $P<0.621$.

## The two reference curvatures

Put $\Psi(x)=\psi(x/\pi)$. The coefficients of $\Psi_x$ and $K$ against $\sqrt2\sin(jx)$ for odd $j$ have common sign $(-1)^{(j+1)/2}$ and magnitudes
$$
 a_j=\frac{2\sqrt2}{\cosh(j\sigma)},\qquad
 b_j=\frac{3\sqrt2}{\cosh(j\pi/2)},\qquad
 \sigma=\frac{\pi \mathcal K(1-m_*)}{2\mathcal K(m_*)}.
$$
All other coefficients vanish. Here $\mathcal K$ is the complete elliptic integral in parameter convention. These formulas follow from the [Jacobi cosine series](https://dlmf.nist.gov/22.11.E2), with modulus $\sqrt m$. Indeed the Euler pendulum gives $\Psi_x=-(4\sqrt{m_*}\mathcal K(m_*)/\pi)\operatorname{cn}(2\mathcal K(m_*)x/\pi-\mathcal K(m_*),\sqrt{m_*})$. For Bernoulli use the angle $3\arctan(\sin u)$ and $ds/du=(1+\sin^2u)^{-1/2}$, starting at $u=\pi/2$. Its curvature is $3w$ where $w=\cos u/\sqrt{1+\sin^2u}$, $w_s^2=1-w^4$ and $w_s(0)=-1$. Thus $w=-\operatorname{cn}(\sqrt2s-\mathcal K(1/2),1/\sqrt2)$ by the [Jacobi differential equation](https://dlmf.nist.gov/22.13.E14). The period in $s$ is $4\mathcal K(1/2)/\sqrt2$.

For short scalar checks, Parseval gives $E_*=\pi^2\sum a_j^2\in(28.1099,28.11)$. The sum decreases in $\sigma$. At $1.11441$ the first three terms times $\pi^2$ exceed $28.1101$. At $1.11443$ those terms plus the tail bound $32e^{-14\sigma}/(1-e^{-4\sigma})$, all multiplied by $\pi^2$, are below $28.1095$. On the resulting interval, $|a_j-b_j|$ for $j=1,3,5$ is bounded by $0.0153,0.1234,0.0183$ respectively. For $j\ge7$, $0<b_j<a_j$ and the same geometric tail has square root below $0.0024$. All these comparisons follow with $3.14159<\pi<3.14160$ by bounding $e^y$ for $0\le y\le8$ by its series through degree $36$ with error at most $8^{37}/(37!(1-8/38))$, using reciprocals and squaring for negative or doubled arguments.

Thus $\|\Psi_x-K\|_2^2\le0.0153^2+0.1234^2+0.0183^2+0.0024^2<0.126^2$. Adding $P/\pi$ gives $0.126+0.621/\pi<0.324$, as asserted.
