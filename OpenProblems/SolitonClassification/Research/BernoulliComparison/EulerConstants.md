# Euler reference constants from three nonconstant terms

Here is a short alternative to the 120-term elliptic bounds in [the calibration argument](../LowBending/ZeroTurnCalibration.md). No trajectory bounds are used. The two scalar substitutions reduce the series parameter below $0.00215$.

Use the parameter convention
$$
 K(m)=\int_0^{\pi/2}\frac{dx}{\sqrt{1-m\sin^2x}},\qquad
 E(m)=\int_0^{\pi/2}\sqrt{1-m\sin^2x}\,dx.
$$
Let $m_*$ be the unique root of $2E-K=0$ in $(0,1)$, by monotonicity and the endpoint limits. Set $M(t)=4t/(1+t)^2$. The Landen identities for $0<t<1$ are
$$
 K(M(t))=(1+t)K(t^2),\qquad
 (1+t)E(M(t))=2E(t^2)-(1-t^2)K(t^2).
$$
For a direct check substitute $\sin x=(1+t)\sin r/(1+t\sin^2 r)$. Then $\sqrt{1-M(t)\sin^2 x}=(1-t\sin^2 r)/(1+t\sin^2 r)$ and the first identity follows. For the second, after substitution the left integrand minus the right integrand is the derivative in $r$ of
$$
 \frac{2t\sin r\cos r\sqrt{1-t^2\sin^2 r}}{1+t\sin^2 r},
$$
which vanishes at both ends.

Write $t^2=M(v)$, $z=v^2$, $k=2K(z)/\pi$, $e=2E(z)/\pi$. Applying the identities twice shows that the sign of $2E(M(t))-K(M(t))$ is that of
$$
       8e-A(t,v)k,\qquad A(t,v)=4(1-v^2)+(3+2t-t^2)(1+v)^2 .
$$
Taking $r=l+10^{-12}$ gives the following rational comparisons. The middle column satisfies $M(l)<t^2<M(r)$.

| $t$ | $l$ | Bound for $8e-Ak$ |
|---:|---:|---:|
| $0.411437101$ | $0.046332571048$ | $>2\cdot10^{-9}$ |
| $0.411437103$ | $0.046332571542$ | $<-2\cdot10^{-9}$ |

To verify the signs, $l^2<z<r^2<0.00215$ and the Wallis expansions give
$$
 k_3=1+z/4+9z^2/64+25z^3/256,\qquad
 e_3=1-z/4-3z^2/64-5z^3/256 .
$$
Indeed the coefficients at powers $j\ge1$ are $b_j^2$ and $-b_j^2/(2j-1)$ with $b_j=\binom{2j}j/4^j$. Both $k-k_3$ and $e_3-e$ are between zero and $z^4/(1-z)<3\cdot10^{-11}$. In the first row substitute $r$ into $A,k_3,e_3$ and include both errors in the adverse direction. In the second row substitute $l$ and omit the errors. Here $A$ increases in $v$ on the stated intervals.

It follows that $0.826114765<m_*<0.826114767$. For the unit Euler leaf used in [the angular estimates](ReturningAngleModes.md), quadrature of the pendulum equation gives $\lambda=4K(m_*)^2$ and $E_*=2(2m_*-1)\lambda$. Indeed, set $\sin(\psi/2)=\sqrt{m_*}\sin r$ in the time from one turning point to the other. This gives $1=2K(m_*)/\sqrt\lambda$. The cosine integral for closure is $2(2E(m_*)-K(m_*))/\sqrt\lambda$, and integration of $\psi'^2=2\lambda(\cos\psi+2m_*-1)$ gives the second identity. Thus for $m_*=M(t)$,
$$
 E_*=8(6t-1-t^2)\left[(1+v)(\pi/2)k\right]^2 .
$$
All factors are increasing on the indicated intervals. The same two rows, with $3.1415926<\pi<3.1415927$, give
$$
 28.109901<E_*<28.109904,\qquad 21.5<\lambda<21.56 .
$$
The [optional fraction check](landen.py) reproduces just the displayed endpoint comparisons. The proof uses no ODE integration or parameter grid.
