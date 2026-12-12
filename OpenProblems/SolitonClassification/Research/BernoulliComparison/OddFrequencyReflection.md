# Reflection after half-period symmetry

**Theorem.** In the setup of [the half-period estimate](HalfShiftEnergy.md), suppose
$$
                     \theta(t+1)=-\theta(t).
$$
Then the angular coefficient vanishes, $\theta(-t)=\theta(t)$, and the curve has an inflection at the similarity center. Consequently the [centered dilation theorem](AnalyticCentered.md) identifies it with the once-covered Bernoulli lemniscate up to similarity.

Use normalized integration $\langle f\rangle=\tfrac12\int_0^2 f$, $e_j=\sqrt2\cos(j\pi t)$, $s_j=\sqrt2\sin(j\pi t)$. Continue to write $\mathcal A$ for the zero-mean periodic primitive. The coordinates of $\mathcal A\tau$ for $\tau=(\cos\theta,\sin\theta)$ have even and odd frequencies respectively. Write
$$
 x=\mathcal A\tau+(c,c_y),\qquad
 F=\kappa''+\kappa^3/2=d^4(H-bQ),\qquad H=\det(x,\tau),\quad Q=x\cdot\tau.
$$
The even-frequency part of this equation reads $0=-c_y\cos\theta-b(x-(0,c_y))\cdot\tau$. If $b\ne0$, the distance of $x$ to $(-c_y/b,c_y)$ is constant, impossible for a regular closed curve of turning number zero. Thus $b=0$ and $c_y=0$.

In what follows subscripts $\mathrm e,\mathrm o$ denote **reflection** parity under $t\mapsto-t$. Set
$$
 q=\theta_{\mathrm e},\qquad m=\theta_{\mathrm o},\qquad K=q',\quad p=m',
 \qquad V=\tfrac32 K^2+\tfrac12 p^2 .
$$
By the choice of phase, $m$ has only odd sine modes of frequencies at least $3$, so $p$ has only odd cosine modes of frequencies at least $3$. We aim to show $p=0$ using
$$
                        p''+Vp=d^4 H_{\mathrm e}.                      \tag{1}
$$

## A small improvement in angular proximity

Put $\eta=\theta-\psi$ for the [Euler reference](PeriodicAngleModes.md), $P_0=\|\eta'\|_2$ and $X=\|\eta\|_2^2$. Using equation (1) of the full-period proof and its preliminary bounds, $X<0.005$, $P_0^2\ge39.34X$ and
$$
 |\langle\eta,e_1\rangle|\le
 \left(0.381/(3\pi)+0.656\sqrt{0.005/39.34}\right)P_0\le0.048P_0 .
$$
As frequency $2$ is absent,
$$
 X\le (1/(9\pi^2)+8\cdot0.048^2/9)P_0^2\le0.01331P_0^2 .
$$
Using $P_0^2\le0.165+21.56X$ and the supremum estimate of the same proof gives
$$
                 P_0<0.482,\quad X<0.0031,\quad
                 \sqrt X<0.056,\quad\|\eta\|_\infty<0.21 .             \tag{2}
$$

## A lower bound on the left of (1)

Assume $\sigma=\|p\|_2>0$. Set $u=p/\sigma=v+h$ with $v$ its projection onto $e_3$. Use
$$
 g^2=\sum_{j=5,7,\ldots}\frac{j^2-9}{16}\langle h,e_j\rangle^2,\qquad g\ge0 .
$$
We prove
$$
              \|u'\|_2^2-\langle Vu^2\rangle
              \ge37.88-64.13g+84.24g^2>25.6 .                        \tag{3}
$$

We first record the sign of a reference coefficient. Write $C=\cos\psi$, $C_j=\langle C,e_j\rangle$. We have $C_2<-0.563$ since $C$ increases on $[0,1/2]$ and the [returning arc estimate](ReturningAngleModes.md) gives its magnitude. The [half-period estimate](HalfShiftEnergy.md) gives $\|C_{\ge4}\|_2<0.128$, $\|C_{\ge6}\|_2<0.030$, $\|C_{\ge8}\|_2<0.010$. Projecting $C''=\lambda(1-3C^2)-E_* C$ gives
$$
 C_j=\frac{3\lambda}{j^2\pi^2-E_*}\langle C^2,e_j\rangle \qquad (j\ge2).
$$
The product rule for cosines yields
$$
 \begin{aligned}
 \langle C^2,e_4\rangle
 &\ge0.563^2/\sqrt2-\sqrt{2/3}\cdot0.030-\sqrt2\cdot0.128\cdot0.010 ,
       & C_4&>0.098,\\
 \langle C^2,e_6\rangle
 &\le\sqrt2[-0.563(0.098-0.010)+0.128\cdot0.010],
       & C_6&<-0.013 .
 \end{aligned}
$$
Indeed the terms other than the indicated low products are bounded by $\sqrt2\sum_{j\ge4}|C_j C_{j+k}|$ for $k=4,6$. In particular $C_6/\sqrt2<-0.008$.

For odd $j\ge5$ write $b_j^2=16/(j^2-9)$. Then $\sum b_j^2=16(1/2+1/4+1/6)/6$ by telescoping. Thus
$$
 \|h\|_2\le g,\quad \|h\|_\infty\le2.212g,\qquad
 |\langle h^2\cos(k\pi t)\rangle|\le d_k g^2,\quad
 (d_2,d_4,d_6)=(0.373,0.288,0.236).
$$
For the last estimates use the two-class bound of (3) in the half-period proof. Indeed $\sum b_j^2b_{j+k}^2<4d_k^2$. The sums through $j=25$ plus $289/(6\cdot25^3)$ are below $0.5565,0.3300,0.2227$ respectively, using $b_j^2\le17/j^2$ from $j=27$ on.

Put $P=u^2-1$. The coefficient estimates above give
$$
 \begin{aligned}
 \langle CP\rangle
 &\le -0.008(1-\|h\|_2^2)+\sqrt2(1/\sqrt3+0.010)g\\
 &\quad+\left(\sqrt{2/3}\,d_2+\sqrt2\cdot0.128\,d_4+0.030\cdot2.212\right)g^2\\
 &\le-0.008+0.831g+0.432g^2 .
 \end{aligned}
$$
Here $2\langle Cvh\rangle$ uses the projection of $Cv$ onto frequencies at least $5$, with the two shifted coefficient sequences starting at $2$ and $8$. Also
$$
 \|P\|_2^2=\langle u^4\rangle-1
 \le0.5+0.943g+4.44g^2+9.86g^3+6.40g^4
 \le(0.71+0.67g+3.6g^2)^2 .
$$
To see this, the constant part is $1.5(1-\|h\|_2^2)^2-1$, the linear part at most $2b_9g$, and the quadratic part at most $6\|h\|_2^2+6d_6g^2$. The cubic term is bounded by $4\|vh\|_2\|h^2\|_2\le4\sqrt{1+d_6}\cdot2.212g^3$. The last term is at most $2.212^2g^4$. The square majorant follows by expansion, with a positive quadratic after removing the constant and linear terms of the difference and dividing by $g^2$.

With $r=K-\psi'$ we have $\|r\|_2^2+\|p\|_2^2=P_0^2$. Expanding $V=\tfrac32E_*+3\lambda C+3\psi'r+\tfrac32r^2+\tfrac12 p^2$ and using $\langle P\rangle=0$ gives
$$
 \begin{aligned}
 \langle Vu^2\rangle
 &\le42.42-64.5\cdot0.008+64.68(0.831g+0.432g^2)\\
 &\quad+12.22(0.71+0.67g+3.6g^2)
       +0.349[(1.415+2.212g)^2-1] .
 \end{aligned}
$$
Indeed $\langle V\rangle\le1.5E$, $3\|\psi'\|_\infty P_0<12.22$ and $1.5P_0^2<0.349$. Subtracting this from $\|u'\|_2^2=9\pi^2+16\pi^2g^2\ge88.82+157.9g^2$ gives (3).

## Removing the translation

Let $S=\sin\psi$, $s=\sin\theta$, $T_q=(\cos q,\sin q)$, $N_q=JT_q$ and
$$
 x_A=\mathcal A(T_q\cos m),\qquad x_B=\mathcal A(N_q\sin m).
$$
Here $x_A$ is odd and $x_B$ is even under reflection. Define $H_A=\det(x_A,T_q)$, $Q_A=x_A\cdot T_q$. Then
$$
             H_{\mathrm e}=Q_A\sin m-x_B\cdot N_q\cos m+c s_{\mathrm e}.
$$
Since $F N$ is a periodic derivative, $\langle F,s\rangle=0$. Use
$$
 \rho=\frac{\langle u,s_{\mathrm e}\rangle}{\|s_{\mathrm e}\|_2^2},
 \qquad U=u-\rho s_{\mathrm e},\qquad \|U\|_2\le1 .
$$
We have $|\rho|<0.522$. Indeed $\|s_{\mathrm e}-S\|_2<0.056$ and $\|S\|_2^2=2/3$. For a vector $v$ of distance at most $\delta<\|S\|_2$ from $S$ the inversion $v/\|v\|_2^2$ lies in the ball with center $S/(\|S\|_2^2-\delta^2)$ and radius $\delta/(\|S\|_2^2-\delta^2)$, as is seen by squaring. Since $u\perp e_1$, the bound follows from $(0.29+0.056)/(2/3-0.056^2)<0.522$.

Consequently
$$
 \langle F,u\rangle=d^4\langle Q_A\sin m-x_B\cdot N_q\cos m,U\rangle
                         -\rho\langle F_{\mathrm o},s_{\mathrm o}\rangle .        \tag{4}
$$
Recall that $d^4<400$ and $\|F\|_2<75.3$. Since $m$ has only odd sine modes starting at $3$,
$$
 \|m\|_2\le\sigma/(3\pi),\qquad
 \|m\|_\infty\le\sqrt{1/4-2/\pi^2}\,\sigma<0.218\sigma .
$$
Thus the last term of (4) has magnitude at most $0.522\cdot75.3\,\sigma/(3\pi)<4.18\sigma$, since $s_{\mathrm o}=\cos q\sin m$.

## The term involving the tangent coordinate

We have $\langle K,H_A\rangle=\langle\cos m\rangle\ge1-X/2>0.9984$ by integrating $Q_A'=\cos m-KH_A$. The first coordinate of $T_q\cos m$ is the even part of $\cos\theta$. It has only frequencies $\ge2$ by closure and half-period symmetry, and its norm is at least $1/\sqrt3-0.056$ by (2). Therefore
$$
 \|Q_A\|_2^2=\|x_A\|_2^2-\|H_A\|_2^2
 \le[1-0.75(1/\sqrt3-0.056)^2]/\pi^2-0.9984^2/(9\pi)<0.214^2 .
$$
In (4) the projection correction $d^4\rho\langle Q_A\sin m,s_{\mathrm e}\rangle$ thus has magnitude at most $400\cdot0.522\cdot0.214\,\sigma/(3\pi)<4.75\sigma$.

The principal part has a favorable sign in the reference geometry. Write $x_*=(\xi,-\psi'/\lambda)$ as in [the signed-area proof](PeriodicAreaMode.md) and $H_*=\det(x_*,(\cos\psi,\sin\psi))$. Then
$$
 \psi'H_*=\psi'\xi\sin\psi+(E_*/\lambda+2C)C\ge -E_*^2/(8\lambda^2)>-0.215 .
$$
On $(0,1/2)$ one has $\psi'<0$, $\sin\psi>0$ and $\xi<0$, since $\xi'=C$ is increasing there with zero integral. The other quarters give the same product by symmetry. Since $x_A-x_*$ is the zero-mean primitive of an $L^2$ error below $0.056$, its supremum norm is at most $0.056/\sqrt3$ by Fourier Cauchy–Schwarz. Thus $\|x_A\|_\infty<0.456$ and
$$
 \|H_A-H_*\|_2\le0.056/\pi+0.423\cdot0.056<0.042,\qquad
 \|KH_A-\psi'H_*\|_2\le0.482\cdot0.456+8.45\cdot0.042<0.575 .
$$
After integration by parts,
$$
 \begin{aligned}
 d^4\langle Q_A\sin m,u\rangle
 &=d^4\langle(KH_A-\cos m)(1-\cos m)\rangle/\sigma\\
 &\ge-200\left[\frac{1.215}{(3\pi)^2}+
               \frac{0.575\cdot0.218}{3\pi}\right]\sigma
 >-5.40\sigma .
 \end{aligned}
$$

## The primitive term

The first mode of $x_B$ needs separate treatment. Let
$$
 f=\frac{3\pi}{\sigma}N_q\sin m,\qquad z=N_q\cos m\,U,\qquad
 a=\langle f_y,s_1\rangle,\quad b_1=\langle z_y,e_1\rangle
$$
with $y$ denoting the second coordinate. Both vector norms in $L^2$ are at most one. The first coordinates have even frequencies, and the second coordinates have odd frequencies. In addition $f$ is odd and $z$ even under reflection. Since $\mathcal A s_1=-e_1/\pi$ and the primitive operator on the remaining modes of $f$ has norm at most $1/(2\pi)$,
$$
 \pi\langle\mathcal A f,z\rangle
 \le -ab_1+\tfrac12\sqrt{(1-a^2)(1-b_1^2)}
 \le\tfrac12+(a-b_1)^2/8 .                                         \tag{5}
$$
The last inequality uses the arithmetic-geometric mean inequality and discards $-3(a+b_1)^2/8$.

We check $|a-b_1|<0.69$. Write $u_j=\langle u,e_j\rangle$. Then $3\pi m/\sigma=\sum_{j\ge3}(3/j)u_j s_j$ over odd indices. Replace $\cos q\operatorname{sinc}m$ in $a$ by $C$, where $\operatorname{sinc}v=\sin v/v$ with value $1$ at zero. The resulting error is at most $\sqrt2\cdot0.056+0.21^2/6$ by (2). In $b_1$ replace $U$ by $u$ with error at most $0.522/2$ since $|\cos q\cos m\,s_{\mathrm e}|\le1/2$, then replace $\cos q\cos m$ by $C$ with error at most $\sqrt2\cdot0.056$. For the two reference expressions the difference is
$$
 \sum_{j\ge3}\frac{u_j}{\sqrt2}
       \big[(3/j-1)C_{j-1}-(3/j+1)C_{j+1}\big].
$$
The term at $3$ has coefficient bounded by $\sqrt2\cdot0.128$. For $j\ge5$ the coefficient vector has norm at most $(0.128+1.6\cdot0.030)/\sqrt2$. Thus the absolute difference, including the errors, is at most
$$
 \sqrt{2\cdot0.128^2+(0.128+1.6\cdot0.030)^2/2}
       +2\sqrt2\cdot0.056+0.21^2/6+0.522/2<0.69 .
$$
From (5) it follows that
$$
 d^4\langle x_B\cdot N_q\cos m,U\rangle
 \le\frac{400}{3\pi^2}\left(\tfrac12+0.69^2/8\right)\sigma<7.56\sigma .
$$

## Conclusion

The four estimates in (4) give
$$
 \langle F,u\rangle>-(4.18+4.75+5.40+7.56)\sigma>-22\sigma .
$$
Equation (1) and integration by parts instead give $\langle F,u\rangle<-25.6\sigma$ by (3). This contradiction proves $p=0$. Thus $m=0$ by zero mean, $\theta$ is even, and $x_B=0$. Now $F$ is odd and $H_{\mathrm e}=c s_{\mathrm e}$, so $c=0$. Hence $x(0)=0$ by oddness of $x_A$, and $\kappa(0)=0$ by evenness of $\theta$. This is the required centered inflection.
