# The complex inner equation has a nontrivial scattering map

Use the analytic periodic function $H$, period $P$ and frequency $\kappa=2\pi/P$ of [InnerObstruction.md](InnerObstruction.md). We prove that the first-mode coefficient computed there occurs in an actual change of asymptotic phase for solutions, not only in a formal series. We work with the limiting complex equation
$$
                         \frac{dq}{dz}=1-\frac{H(q)}{z}.              \tag{1}
$$
The independent variable for scattering is real $q$ increasing from $-\infty$ to $+\infty$. The dependent variable $z$ is complex and stays well below the real axis.

**Theorem.** Let
$$
              A=\lim_{n\to\infty}(-i)^{1-n}\widehat V_n(1).
$$
By [the coefficient estimate](InnerObstruction.md), $|A|>3/50$. For $\operatorname{Im}I$ sufficiently large there is a solution $z(q;I)$ of $dz/dq=(1-H(q)/z)^{-1}$ on the entire real line satisfying
$$
 \lim_{q\to-\infty}(q-z(q;I))=I,\qquad
 \lim_{q\to+\infty}(q-z(q;I))=F(I).
$$
The incoming asymptote determines this solution uniquely. The outgoing phase is analytic, $F(I+P)=F(I)+P$, and
$$
         F(I)=I-2\pi i A\,e^{i\kappa I}
                        +O(e^{-2\kappa\operatorname{Im}I}).            \tag{2}
$$
The corresponding amplitude $r$ in Section 1 of [InnerObstruction.md](InnerObstruction.md), continued along the inverse phase contour there, has
$$
         \frac{r_{\rm out}}{r_{\rm in}}
                      =\frac1{F'(I)}
                      =1-2\pi\kappa A\,e^{i\kappa I}
                            +O(e^{-2\kappa\operatorname{Im}I})           \tag{3}
$$
for nonzero incoming amplitude. In particular both changes are nontrivial.

The argument is given directly by a linear equation in the Borel variable and contour integration. It proves a result about (1). The global matching to the finite-$m$ closure problem of [MirrorDefect.md](MirrorDefect.md) is a separate question.

## 1. A linear equation with a simple singular coefficient

Work with the Banach algebra of Fourier series in $q$ with norm
$\sum_{j\in\mathbb Z}|a_j|e^{\nu |j|}$ for a sufficiently small $\nu>0$. Analyticity of $H$ near the real axis puts it in this algebra, by translation of the Fourier contour. Let $X$ be the closed subspace with zero mean. Write $\langle\cdot\rangle$ for the mean and define on $X$
$$
    D=\partial_q^{-1}\quad\text{with zero mean},\qquad
    Kf=H f-\langle H f\rangle .
$$
The Fourier multiplier of $D$ is $1/(ij\kappa)$ for $j\ne0$. These are the operators of the coefficient proof divided by $\kappa$.

Let $U(0)=0$ in $X$ and solve
$$
    B=U',\qquad (1-\zeta D)B=H+K U.                                  \tag{4}
$$
Here prime denotes the derivative in $\zeta$. For $|\zeta|<\kappa$ this is a regular linear equation, and substitution of (3)–(4) of the coefficient proof gives the Taylor series
$$
             B(\zeta)=\sum_{n\ge1} h_n'\frac{\zeta^{n-1}}{(n-1)!}
$$
where $h_n'$ denotes the $q$ derivative. Equivalently this follows by coefficient recursion in (4). The analytic solution continues along any finite path avoiding the points $ij\kappa$, $j\ne0$. Indeed the multiplier $(1-\zeta D)^{-1}$ is bounded and analytic on compact sets off these points. Iterating the integral equation on small disks gives existence and uniqueness there, with growth bounded on finite paths by the integral inequality. On a simply connected cut region these continuations agree.

On any ray $\arg\zeta=\theta$ with $\theta\ne\pi/2\bmod\pi$, the norm of the inverse multiplier is at most $1/|\cos\theta|$, by minimizing the distance to one along the line of possible values of $\zeta/(ij\kappa)$. Hence $B$ and $U$ grow at most exponentially in $|\zeta|$ on this ray.

Set
$$
          W=D B-\frac{\langle H U\rangle}{\zeta},
$$
with the removable singularity filled at zero. This takes values in the full algebra and obeys
$$
                  \partial_q W=B,\qquad B=H+\zeta W+H U .             \tag{5}
$$

## 2. The residue at the positive first frequency

Put $\zeta_0=i\kappa$, $t=\zeta-\zeta_0$, and let $\Pi_1$ denote the projection onto $e^{i\kappa q}$. Augment $U$ by a final scalar coordinate equal to one. Its differential equation near $\zeta_0$ has the form
$$
      Y'=(N/t+C(t))Y,\qquad
      N(u,v)=(-\zeta_0\Pi_1(Ku+v H),0)
$$
with $C$ analytic. Since $\langle H\rangle=0$, $\Pi_1K\Pi_1=0$, so $N^2=0$.

On a fixed branch cut from $\zeta_0$ upwards, near $t=0$ put
$Y=(1+N\log t)Z$. Then
$$
                   Z'=(1-N\log t)C(t)(1+N\log t)Z .
$$
The coefficient is bounded by $C_1(1+|\log|t||^2)$ throughout one full turn of the argument. Along radial segments this bound is integrable, so $Z$ stays bounded and has a limit with error $O(|t|(1+|\log|t||^2))$. The limits agree for all arguments in the slit disk since the integrated bound along an arc tends to zero. Call this common limit $Z_0$. Substituting into the differential equation for $Y$ and using $N^2=0$ shows
$$
       B=\frac{c e^{i\kappa q}}{t}+O(1+|\log|t||^2),\qquad
       W=\frac{c e^{i\kappa q}}{i\kappa\, t}+O(1+|\log|t||^2).          \tag{6}
$$
These estimates hold in the Fourier algebra on both sides of the cut. The mean term in $W$ is only of logarithmic size since $\zeta_0\ne0$.

At $\zeta=i\kappa x$, $0<x<1$, the first Fourier coefficient of $B$ is
$$
             \sum_{n\ge1}(-i)^{1-n}\widehat V_n(1)x^{n-1}.
$$
Multiplying by $1-x$ and passing to $x\uparrow1$ gives $A$ by convergence of the sequence. Comparing with (6) gives $c=-i\kappa A$. Thus the pole term of $W$ is $-A e^{i\kappa q}/t$.

## 3. Two genuine first integrals

Choose $0<\delta<\pi/4$ and let $\theta_R=\pi/2-\delta$, $\theta_L=\pi/2+\delta$. Define
$$
            I_j(q,z)=q-z+
                \int_0^{e^{i\theta_j}\infty} e^{-z\zeta}W(q,\zeta)\,d\zeta,
                              \qquad j=R,L.                          \tag{7}
$$
The integral converges for $\operatorname{Re}(ze^{i\theta_j})$ sufficiently large. There, in any narrower cone where $\operatorname{Re}(ze^{i\theta_j})\ge c_0 |z|$ for fixed $c_0>0$, its size is $O(1/|z|)$ and the size of its $z$ derivative is $O(1/|z|^2)$ as $|z|\to\infty$, by the ray bounds. Both estimates are uniform for real $q$ by periodicity. Each integral term is periodic in $q$.

Write $\mathscr L$ for the Laplace integral on the indicated ray. Then
$$
 \partial_q I_j=1+\mathscr L B,\qquad
 \partial_z I_j=-1-\mathscr L(\zeta W),\qquad
                  \mathscr L U=z^{-1}\mathscr L B .
$$
The last equality is integration by parts with $U(0)=0$. Substituting (5) gives
$$
              \partial_z I_j+(1-H/z)\partial_q I_j=0 .
$$
The differentiation in $q$ is justified by (5) and convergence, or by holomorphy on a smaller strip. These are first integrals of (1).

At $z=x-iR_0$ with $x$ in a fixed compact real interval and $R_0\to+\infty$, subtract the two integrals. Choose a fixed imaginary height $h$ strictly between $\kappa$ and $2\kappa$ and deform the portions below $h$ inside the sector cut vertically from $i\kappa$ to $ih$. The two tails and the horizontal pieces of the contour contribute $O(e^{-hR_0})$ by the ray estimates and boundedness on the compact horizontal pieces up to each bank of the cut. On the vertical slit the common pole terms cancel in the two boundary values. By (6) the integral of the remainder there is bounded by
$$
             C e^{-\kappa R_0}\int_0^{h-\kappa}
                           e^{-R_0 u}(1+|\log u|^2)\,du
                  = O\left(e^{-\kappa R_0}\frac{1+\log^2 R_0}{R_0}\right).
$$
Away from the tip the continued coefficients on each bank are bounded. The contribution around a small circle about the tip is calculated by (6), since the remainder is integrable. The positive orientation goes out along the right ray and back along the left, giving
$$
       I_R-I_L=-2\pi i A e^{i\kappa(q-z)}
                         +o(e^{-\kappa R_0}).                         \tag{8}
$$

## 4. From sectorial first integrals to scattering

First suppose $|\operatorname{Re} I|\le 3P$ and $\operatorname{Im} I$ is large. For $q\le0$ solve $I_L(q,z)=I$ near $z=q-I$. Indeed for $|z-(q-I)|\le1$ the quantity $\operatorname{Re}(ze^{i\theta_L})$ is bounded below by a positive constant times $|q|+\operatorname{Im} I$ for large $\operatorname{Im} I$. The integral in (7) therefore has modulus less than $1/2$ and $z$ derivative of modulus less than $1/2$. Subtracting $q-z$ in that equation gives a contraction for the bounded correction $z-(q-I)$. Its solution is analytic in $I$, and differentiating the constant first integral shows it solves the equation for $z(q)$ since $\partial_z I_L\ne0$. As $q\to-\infty$ the correction tends to zero, giving the prescribed incoming asymptote. Conversely any solution with this asymptote has $I_L$ constant equal to $I$ on a negative half-line and coincides there by the contraction, hence agrees throughout its continuation.

At $q=0$ define $F(I)=I_R(0,z(0;I))$. Equation (8) and $z(0;I)=-I+O(1/|I|)$ give
$$
        F(I)-I=-2\pi i A e^{i\kappa I}
                         +o(e^{-\kappa\operatorname{Im}I}).           \tag{9}
$$
Solve $I_R(q,z)=F(I)$ for $q\ge0$ by the same contraction about $q-F(I)$. The right ray has the required lower bound on that half-line. At zero this solution coincides with the incoming one by uniqueness in its disk, so we have constructed the whole trajectory and its outgoing asymptote.

Replacing the solution by $z(q-P;I)$ changes both asymptotic phases by $P$. By uniqueness this implies $F(I+P)=F(I)+P$ where the initial ranges overlap, giving the solution and the analytic function for all real parts by translation. Therefore $F(I)-I$ is holomorphic in $e^{i\kappa I}$ on a punctured disk. By (9) it extends over zero, and its Taylor expansion gives (2) including the stated second-order remainder.

Finally along this trajectory the multiplier from the equation for $r$ in [InnerObstruction.md](InnerObstruction.md) reads
$$
                  r(1-H(q)/z)\partial_I z=\text{constant}.
$$
In fact $G/Z=H/z$ under the transformations of that paper and $q$ is independent of the varied initial value. The variation $\partial_I z$ tends to $-1$ at the incoming end and $-F'(I)$ at the outgoing end by the derivative estimates in (7). It is nonzero along the trajectory by the linear variational equation, and $1-H/z$ stays away from zero. Thus any nonzero incoming $r$ continues with the ratio in (3). Differentiating the convergent Taylor expansion at zero proves the last estimate there.
