# Homogeneous functions of the critical tangent energy and the energy–length product increase on some high records

For the unit tangent in normalized arclength $x\in\mathbb R/(2\pi\mathbb Z)$, let $H=\sum_{j\in\mathbb Z}|j|\,|\widehat T_j|^2$. Let $U=EL$ be the physical energy–length product. For every $C>0$ there is a smooth primitive closed planar flow of turning number zero on which $H>C$ and $U>C$, with both derivatives strictly positive at the initial slice and on a subsequent nonempty interval. A second family has the same conclusions with $H'<0$ and $U'>0$. In particular, both signs of the growth rate of the two critical signed Fourier energies occur at arbitrarily high increasing records of $U$. These are separate solutions for the different levels and signs.

A third family attains positive-time records where $U'>0$ and $(H/\sqrt U)'=0$. At each such record every positive $C^1$ function of $(\sqrt U,H)$ that is homogeneous of positive degree increases strictly. The general bound $L(t)=O((1+t)^{1/4})$ for each individual smooth closed flow remains open. The geometric arguments below are written proofs. The accompanying Python program verifies the rational enclosures using the standard library. Run `python check.py` from this directory.

## A closed seed

Take the initial radius $L/(2\pi)=1$ and the material arclength coordinate $x$. Put

$$
T(x)=e^{i\vartheta(x)},\qquad
\vartheta=a\sin x+\tfrac{3}{50}\sin(3x).
$$

The mean imaginary part vanishes by reflection. At $a_-=2.382399$ the real mean is positive, and at $a_+=2.382400$ it is negative. Thus for some $a$ between the two bounds the arclength primitive $X(x)=\int_0^x T(y)dy$ is a regular closed curve. Its tangent angle has a periodic lift and hence degree zero.

At the initial slice set $k=\vartheta_x$, $f=k_{xx}+k^3/2$ and let $V$ be the mean-zero angular tangential speed with $V_x=\langle kf\rangle-kf$, where brackets denote the normalized angular average. Uniform arclength is maintained to first order because the relative metric derivative is $V_x+kf$. The angular tangent rate is $T_t=i h T$ with $h=-f_x+Vk$. The zero Fourier mode of $V$ selects the angular origin. Angular translation preserves $H$ at every time. With this gauge,

$$
H'=2\operatorname{Re}\sum_j |j|\overline{\widehat T_j}\,\widehat{ihT}_j,\qquad
\frac{U'}{(2\pi)^2}=\frac{\langle k^2\rangle}{2}\langle kf\rangle-\langle f^2\rangle.
$$

On the entire rational interval $[a_-,a_+]$, exact rational interval arithmetic verifies $H'>1/4$ and $U'/(2\pi)^2>9/100$. The script computes the trigonometric polynomials $k,f,iV,ih$ by finite convolution. It bounds $e^{i\vartheta}$ by its degree-31 exponential series in the submultiplicative weighted Wiener norm $\sum_j(1+|j|)|c_j|$. If $S=\|i\vartheta\|$ and $P$ is that truncation, then

$$
\|e^{i\vartheta}-P\|\le\delta=
\frac{S^{32}}{32!}\frac{1}{1-S/33}.
$$

In the bilinear expression for $H'$, the resulting error is at most $2\delta\|ih\|(2\|P\|+\delta)$. The closure signs at the two endpoints are checked with the same norm. The decimal endpoints above are exact rationals. [Reproducible rational Fourier verification](check.py)

For the opposite sign, use the lifted angle

$$
\vartheta=a\sin x+0.035984\sin(3x)+0.00119\sin(5x),
\qquad 2.3911894\le a\le2.3911895 .
$$

The closure signs are again opposite at the two rational endpoints. The same rational calculation gives $U'/(2\pi)^2>0.000235$ and $H'<-0.0002375$ on this whole interval. In particular, an inequality $H'/H\ge c\,U'/U$ with any nonnegative $c$ fails at some arbitrarily high positive records. Such an inequality with fixed $c>1/2$ on all times would have bounded $U$, by Cauchy–Schwarz applied to the Fourier series.

## Primitive curves at arbitrary levels

An $n$-fold traversal of the seed inherits the same physical evolution over each copy. Its energy product and its derivative are $n^2$ times those of the seed, and its critical tangent energy and derivative are $n$ times those of the seed. The latter follows directly by inserting $T(nx)$ in the normalized-arclength Fourier series. The tangent energy of all the seeds in the compact interval is bounded below away from zero, by continuity and nonconstancy.

For a primitive perturbation of either seed at fixed $n\ge2$, on a material circle with coordinate $x\in[0,2\pi]$ and speed $n$, take the lifted angle $\vartheta(nx)+\epsilon\sin x$. For the first seed this is

$$
\vartheta_{n,\epsilon}(x)=a\sin(nx)+\tfrac{3}{50}\sin(3nx)+\epsilon\sin x.
$$

Oddness preserves the zero imaginary mean. At each endpoint in $a$, the strict signs of the real mean persist for sufficiently small $|\epsilon|$, so closure can be enforced for every sufficiently small nonzero $\epsilon$. At $\epsilon=0$ both derivative inequalities are strict uniformly on the compact interval of $a$. For fixed $n$, the rate formulas are continuous in the smooth initial tangent, the curvature and the speed. This follows for $H'$ from continuity of the weighted Fourier norms and for $U'$ directly from the displayed integrals. The geometric formulas on the closed perturbed seeds therefore preserve the signs. The formulas extend continuously to the intervening parameters even when the arclength primitive has nonzero displacement; the periodic angular fields give those extensions.

If the tangent admitted a shorter period, the increment of the real lift across that period would be a constant multiple of $2\pi$. Its average increment is zero, so the lift itself would admit that period. Its nonzero Fourier coefficient at frequency one rules this out. A multiple covering in arclength would give precisely such a shorter tangent period. This proves primitivity. Smooth short-time evolution and continuity of both rates produce the positive-time records stated above. At turning number zero the two signed Fourier energies each equal $H/2$.

## A record with stationary spectral ratio

There are primitive, turning-zero flows at arbitrarily high positive-time records for which

$$
U'>0,\qquad \left(H/\sqrt U\right)'=0.
$$

Consequently every positive $C^1$ function $V(\sqrt U,H)$ positively homogeneous of any degree $q>0$ increases at such a record. More generally this holds whenever the radial derivative $DV(z)z$ is positive at the realized pair $z=(\sqrt U,H)$. In fact $z'=(U'/(2U))z$ at the record, so $V'=(U'/(2U))qV$ in the homogeneous case.

Use the closed family $\vartheta=a\sin x+b\sin(3x)+0.00119\sin(5x)$ with $0.036026\le b\le0.036032$, and let $C(a,b)=\langle\cos\vartheta\rangle$. The closure roots for the left and right values of $b$ lie in $[2.39117382,2.39117384]$ and $[2.39117158,2.39117161]$, respectively. On the entire rectangle between these intervals the two partial derivatives satisfy $C_a<-0.5285$ and $C_b<-0.1967$. The endpoint signs therefore give a unique smooth closing parameter $a(b)$ throughout the interval. The rational estimate also gives $e'=U'/(2\pi)^2>0.0003599$ on the full rectangle. At the left endpoint, $2eH'-He'<-0.00006365$. At the right endpoint, $2eH'-He'>0.00007023$. Here $e=U/(2\pi)^2$ at the initial time of the seed, in units with starting speed one. The intermediate value theorem supplies a zero of the spectral ratio derivative.

On the $n$-fold traversal both ratio-rate signs persist, because $H/\sqrt U$ and its physical-time derivative are unchanged. For each fixed $n$, the addition of $\epsilon\sin x$ used above keeps the two partial derivatives of the perturbed closure strictly negative and preserves the endpoint signs in $a$ on the rectangle. This gives a unique continuous closing parameter for every $b$ also after perturbation. Both endpoint signs of the ratio rate persist, and $U'>0$ persists uniformly for every closing parameter. Smooth dependence on the initial data then gives a common short time interval with the same inequalities. At any sufficiently small positive time choose $b$ by the intermediate value theorem. The whole preceding interval has $U'>0$, and the curve is primitive since its arclength angle still has a nonzero first Fourier coefficient. The products and critical tangent energies can be made arbitrarily large by taking $n$ large and then taking the perturbation and time small. The exact rational checks, including both partial derivatives of $C$, are in [check.py](check.py).
