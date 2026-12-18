# Low bending at a centered inflection, by a comparison in turning angle

> A [shorter proof with a full Lean formalization](../Endpoint/README.md) gives the single cover directly, using a boundary projection in place of a contraction argument.

**Theorem.** Let $X$ be a smooth closed immersed planar pure dilation profile for free elastic flow. Suppose some inflection lies at the dilation center and
$$
 U=L\int_0^L k^2\,ds\le36\pi .
$$
Then $X$ is a once-covered Bernoulli lemniscate, up to similarity. There is no force sign or reflection hypothesis.

This proof replaces the one-parameter return calculation in [CenteredShooting](../CenteredShooting/CenteredShooting.md). It uses no enclosure of an ODE trajectory. The separate [two-parameter result](../CenteredShooting/CenteredRotation.md) allows a nonzero rotation coefficient in the equation. The argument here uses pure dilation essentially. The [reflection estimate](AnalyticRotation.md) proves that the angular coefficient vanishes under the same geometric and energy hypotheses. The proof below and its [contraction lemma](HalfArcContraction.md) are written mathematics. Individual Lean results in this project do not yet formalize this entire chain.

## One curvature lobe on a half period

Move the center to the origin. Scale the curve by $a^{1/4}$ when the dilation coefficient is $a>0$. Write $\tau$ for the unit tangent and $N=J\tau$. The normalized equation reads
$$
 F=k_{ss}+k^3/2=-X\cdot N .
$$
Set $X(0)=0$, $k(0)=0$. Uniqueness of the smooth arclength system for $(X,\tau,k,k_s)$ gives $X(-s)=-X(s)$, $k(-s)=-k(s)$. Thus for $d=L/2$ we have $X(d)=0$, $k(d)=0$, and $B=\int_0^d k^2\,ds$ satisfies $d B=U/4\le9\pi$. Both zeros are simple since zero slope there would give a straight line by uniqueness.

Consider the first arc up to a further curvature zero. Reflect so that $k>0$ before this zero. Measure $\theta$ from its initial tangent with $\theta_s=k$. If the turn up to that zero were at most $\pi$, throughout its interior we would have
$$
 F(s)=\int_0^s\sin(\theta(s)-\theta(r))\,dr>0,\qquad
 \frac{d}{ds}\left(k_s\sin\theta-\tfrac12 k^2\cos\theta\right)=F\sin\theta>0.
$$
The quantity in parentheses starts at zero and ends nonpositive, a contradiction. Hence the first lobe turns by more than $\pi$. The same holds in absolute value from the other end by reversal. If there were any interior zero, the two lobes would have disjoint interiors. This contradicts
$$
 \left(\int_0^d |k|\,ds\right)^2\le dB\le9\pi<4\pi^2.
$$
This exclusion alone works up to $U=16\pi^2$. We now have $k>0$ on $(0,d)$ with $\pi<T=\theta(d)\le\sqrt{9\pi}<2\pi$.

The [half-period reduction](CenteredHalfSign.md) has been checked in Lean.

## A short interval for the turn

Let $m=\sin^2(T/4)>1/2$. Closure gives $\int_0^d\cos(\theta-T/2)\,ds=0$. Cauchy–Schwarz applied to $k$ and $\sqrt{\cos(\theta-T/2)-\cos(T/2)}$ gives
$$
 I^2\le dB(2m-1),\qquad
 I=\int_{-T/2}^{T/2}\sqrt{\cos u-\cos(T/2)}\,du
 =4\sqrt2\,m\int_0^{\pi/2}\frac{\cos^2 r}{\sqrt{1-m\sin^2 r}}\,dr.
$$
The last substitution is $\sin(u/2)=\sqrt m\sin r$ on the positive half. The binomial expansion has nonnegative terms. Keeping terms through degree 12 gives $I\ge\sqrt2\pi P(m)$ where
$$
 P(m)=\sum_{j=0}^{12}\frac{\binom{2j}{j}^2}{16^j(j+1)}m^{j+1}.
$$
Indeed $\int_0^{\pi/2}\sin^{2j}r\cos^2r\,dr$ starts at $\pi/4$ and successive terms have ratio $(2j+1)/(2j+4)$ by integration by parts.

Thus $2\pi P^2\le9(2m-1)$. The derivative of $P/\sqrt{2m-1}$ has the sign of $H=(2m-1)P'-P$ and $H'=P'+(2m-1)P''>0$. Two rational evaluations suffice. With $D=2(3.14159)P^2-9(2m-1)$ they give
$$
 H(39/50)<-1/10,\qquad H(7/8)>3/25,\qquad
 D(39/50)>0.016,\qquad D(7/8)>0.007 .
$$
Consequently $39/50<m<7/8$. Since $\sin^2(4.32/4)<39/50$ and $\sin^2(4.85/4)>7/8$ (use the degree 10 lower and degree 12 upper cosine polynomials at $2.16$ and $2.425$, respectively), it follows that
$$
 4.32<T<4.85,\quad |\sin T|>0.9,\quad
 5/12\le z=(\pi/T)^2\le53/100,\quad
 -1/2\le \Omega^2-9/4\le3/20,\qquad \Omega=T/\pi .
$$
Here $3.14159<\pi<3.14160$ and $|T-3\pi/2|<0.4$ suffice.

## A comparison pair with small residuals

Use $\theta$ as independent variable and primes for its derivatives. Write $E=k^2/2$. We have
$$
 E''+E=F/k,\qquad F''+F=1/k,\qquad E'=k_s,\qquad F'=X\cdot\tau .
$$
Both $E,F$ vanish at the ends and have bounded first derivatives. The simple zeros in arclength make $k$ comparable to the square root of the angular distance to the nearer end. Also $\int_0^T k\,d\theta=B$ and $\int_0^T k^{-1}\,d\theta=d$.

Put $S=\sin(\theta/\Omega)$, $t=\sqrt S$, and define
$$
 b=\frac{4}{3z},\quad \alpha=3-b\in[-1/5,49/100],\quad
 \ell=\frac{\alpha}{1-z},\qquad A=\frac{\sqrt{(10+\alpha)/12}}{1-z}.
$$
Compare against
$$
 E_c=A S,\qquad K=\sqrt{2A S},\qquad F_c=\frac{bS^{3/2}+\ell S}{\sqrt{2A}} .
$$
The correction proportional to $S$ allows a nonzero endpoint derivative of $F_c$. Only its value is needed there. Using $2A^2(1-z)=b+7\ell/6$ and $(1-z)(b+\ell)=5/3$ gives
$$
 \rho=F_c/K=\frac{b t^2+\ell t}{2A},\qquad
 r_1=E_c''+E_c-F_c/K=\frac{\ell}{2A}(7t^2/6-t),\qquad
 r_2=K(F_c''+F_c)-1=\alpha t^3(1-t).
$$

## The integrated determinant

Set $u=E-E_c$, $v=F-F_c$, $q=u''+u$ and $h=2/[kK(k+K)]$. Then $1/k-1/K=-hu$ and
$$
 q=v/k-h F_c u-r_1,\qquad v''+v=-hu-r_2/K .
$$
The derivative of $v u'-u v'$ is $v q-u(v''+v)$. The determinant vanishes at the ends, so substituting $v=k(q+hF_c u+r_1)$ gives
$$
 0=\int_0^T\left[kq^2+khF_c u q+h u^2+k r_1 q+(r_2/K)u\right]\,d\theta .
$$
All integrals converge. In particular $u,v$ vanish at least linearly in the angular distance and $q$ is bounded. Completing the square in $u$ yields
$$
 \int k(1-kh F_c^2/4)q^2\le
 \int k |r_1-\rho r_2/2|\,|q|+\int\frac{r_2^2}{4hK^2}.
$$
The coefficients satisfy
$$
 khF_c^2/4\le\rho^2/2\le\frac{25}{6(10+\alpha)}\le\frac37,\quad
 |r_2|\le\frac{27}{256}|\alpha|\le0.106|\alpha|,\quad
 |r_1-\rho r_2/2|\le\frac{|\ell|}{8A}\le0.139|\alpha| .
$$
Indeed $|(1-z)(bt^2+\ell t)|=|(5/3)t^2+\alpha t(1-t)|\le5t/3$. After factoring $\ell/(2A)$ the last residual has bracket
$$
 7t^2/6-t-(1-z)A\rho\,t^3(1-t).
$$
It is at least $7t^2/6-t-t^4(1-t)\ge t^2-t\ge-1/4$ since $t^2(1-t)\le4/27$. It is at most $1/6+(5/6)(256/3125)<1/4$.

Let $M=\sup |u|/(AS)$ on the open arc and $Y^2=\int k q^2$ with $Y\ge0$. The endpoint behavior gives $M<\infty$. Since $k/K\le\sqrt{1+M}$ and $1/(4hK^2)=k(1+k/K)/8$, Cauchy–Schwarz gives
$$
 \frac47Y^2\le0.139|\alpha|\sqrt B\,Y+
 \frac{0.106^2}{8}\alpha^2 B(1+\sqrt{1+M}).                       \tag{1}
$$

## Closing the estimate

The Dirichlet kernel of $\partial_\theta^2+1$ is
$$
 G(\theta,\varphi)=-\frac{\sin(\min(\theta,\varphi))\,\sin(T-\max(\theta,\varphi))}{\sin T}.
$$
It satisfies $|G|\le\Omega S/|\sin T|$. In fact when $w=\min(\theta,T-\theta)\le\pi/2$, the factor nearest that end has absolute value at most $\sin w\le\Omega\sin(w/\Omega)$. For $w\ge\pi/2$ use $1\le\Omega\sin(\pi/(2\Omega))$. Thus $u=\int Gq$ and $\int|q|\le\sqrt d\,Y$ imply
$$
 M\le\frac{\Omega\sqrt d}{A|\sin T|}Y .
$$
If $Y=0$ then $M=0$. Otherwise divide (1) by $Y^2$, multiply by $M^2$, and use this bound on $M/Y$ to find
$$
 \frac47 M^2\le0.139 R M+\frac{0.106^2}{8}R^2(2+M/2),\qquad
 R=\frac{\Omega\sqrt{dB}\,|\alpha|}{A|\sin T|}
 \le\frac{5.32}{0.9}\frac{|\alpha|(5-3\alpha)}{\sqrt{(3-\alpha)(10+\alpha)}} .
$$
Here $\sqrt{1+M}\le1+M/2$. For nonnegative $\alpha$ in the given interval the numerator increases and the denominator decreases. For negative $\alpha$ the bound is below $1.3$ by direct substitution of the extreme factors. Consequently $R\le1.51$ for $\alpha\le1/3$ and $R\le2$ above $1/3$. Substitution of $0.45$ and $0.55$ respectively into the quadratic gives a strict reverse inequality, so
$$
 M<0.45\quad(\alpha\le1/3),\qquad M<0.55\quad(\alpha>1/3).
$$
With $A_0^2=2/[3z(1-z)]$ we conclude
$$
 f=\frac{E}{A_0S}\ge(1-M)\sqrt{\frac{10+\alpha}{10-6\alpha}}>\frac12 .
$$
For the two ranges the lower bounds are $0.55\sqrt{9.8/11.2}$ and $0.45\sqrt{(31/3)/8}$.

The [half-arc contraction](HalfArcContraction.md) now forces $T=3\pi/2$ and $E=A_0 S$. It also reconstructs the Bernoulli leaf. Central inversion supplies its other leaf and the two open half periods have no other curvature zero. This proves the theorem.


**Further consequence.** The [comparison without a bending cap](ReturningArcWithoutEnergyCap.md) replaces the bound on $dB$ in the determinant argument by two identities on the returning arc. The angle interval alone then suffices for a nonnegative centered arc, even allowing interior contacts with zero. The [exact-turn theorem](ExactTurn.md) has a separate Lean proof and requires even less endpoint data at that particular turn.
