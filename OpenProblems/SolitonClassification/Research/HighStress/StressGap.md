# A stress gap for bounded-turn closed profiles

[Lean proof of (1)](../StressGapLaw/README.zh.md) · [Lean proof of (3)](../AngleGap/README.zh.md) · [Closed curves at arbitrary scale](../../SolitonClassification/Gap/ClosedStressGap.lean). The formal proof uses a periodic correction on the limiting circle and works at every stress level.

For a periodic free-elastic similarity support put the similarity center at zero and choose scale so that the dilation $a>0$ and rotation $b$ satisfy $a^2+b^2=1$. Write
$$
 S=(k^2/2)T+k_s N,\qquad A^2=\max |S|,\qquad
 \varepsilon=A^{-2},\qquad w=|S|/A^2,\qquad m=\min w .
$$
A support period repeats $k,k_s,X\cdot T,X\cdot N$. Its signed turn $\alpha$ need not be an integer multiple of $2\pi$. A closed period is a support period with $\alpha\in2\pi\mathbb Z$.

**Stress gap.** Given $C<\infty$, there are constants $\eta>0$, $K<\infty$ such that on every sufficiently high-stress support with $\alpha\in\pi\mathbb Z$, $|\alpha|\le C$, one has
$$
                  m\ge\eta\qquad\text{or}\qquad
                  m\le K\varepsilon^{2/3}.                             \tag{1}
$$
In particular any closed sequence with bounded turning number, $A\to\infty$ and $m\to0$ has
$$
                 \min |S|=O(A^{2/3}).
$$
The small-stress possibility cannot be discarded in general. The [reflected zero-turn expanders](../ReflectedScattering/InfinitelyManyZeroTurnExpanders.md) have unbounded maximum stress and by [the turning estimate](ShortPeriodClassification.md) their minimum relative stress goes to zero.

**More precise statement.** Suppose $A\to\infty$, $|\alpha|\le C$ and
$$
                  m\to0,\qquad \varepsilon m^{-3/2}\to0 .             \tag{2}
$$
Then after reflection if necessary $\alpha>0$. The nearest integer $n$ to $\alpha/\pi$ is positive for all sufficiently large members and
$$
 \frac{\alpha}{n\pi}-1
       =\left(\frac{3}{16}\left(\frac{23}{36}-\frac74\gamma^2\right)
                                 +o(1)\right)\frac{\varepsilon^2}{m^2}. \tag{3}
$$
Here $\gamma$ is the mean of $U^2/2$ for the periodic oscillator $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$. The constant in parentheses has strictly positive limit since $\gamma^2\le1/3$. This contradicts $\alpha\in\pi\mathbb Z$, proving (1) by a sequence argument. The result requires no upper bound on the arclength or number of inflections of the original support.

We prove (3) directly, with error control uniform down to the threshold in (2). The fixed positive lower stress hypothesis in [the bounded rotation law](BoundedRotationLaw.md) does not suffice for this passage.

## 1. Slow variables with a small minimum stress

Identify the plane with $\mathbb C$ and write $d=a+ib$. Use the variables from [SelectedEccentricity.md](SelectedEccentricity.md),
$$
 Y=X/A,\quad \tau=s/A,\quad r=\sqrt w,\quad \Pi=r e^{i\psi},
 \quad e^{i\psi}=S/|S|,\quad d\tau/d\sigma=r,\quad z=x+iy=Y/\Pi .
$$
In particular $r$ denotes a stress amplitude here. The estimates of [SmallPitchLimits.md](SmallPitchLimits.md) give $|Y|\le C_0$ and $|b|\le C_0\varepsilon^{1/3}$. Hence $|d-1|=o(\sqrt m)$ by (2). The phase $\phi$ of the fast oscillator is given by
$$
         k/A=r U,\quad k_s/A^2=r^2 v,\qquad u=U^2/2,\qquad v=U',
 \qquad L=\operatorname{Re}(dz)v+\operatorname{Im}(dz)u .
$$
All fast functions are evaluated at $\phi$. In $\sigma$ time the exact equations read
$$
 Y'=\Pi(u-iv),\qquad
 \Pi'=\Pi(-v/2-iu)L,\qquad
 \phi'=r^2/\varepsilon+UL/2 .                                       \tag{4}
$$
Indeed the angle relative to the stress direction is given by $T=e^{i\psi}(u-iv)$. Its real lift in $[-\pi/2,\pi/2]$ repeats over any support period, so $\alpha$ equals the change of $\psi$. The phase is increasing by (2).

Write $Z=(Y,\Pi)$, $M=(|\Pi|^2+|Y|^2/c)^{1/2}$ with $c=3\gamma$, and $\omega=\sqrt{\gamma/3}$. Denote the first two right sides in (4) by $F_d(Z,\phi)$. Their phase mean is
$$
             \overline F_d=(\gamma\Pi,-dY/3).
$$
We have $|F_d|\le C_1 M$ and $|\partial_Z F_d|\le C_1 M/r$, with real derivatives in the four scalar variables. The factor $1/r$ comes only from differentiating the direction of $\Pi$. On any $\sigma$ interval of fixed bounded length, $M$ is comparable to its initial value $M_0$ by $|M'|\le C_1 M$. Constants below may depend on a fixed length bound but are independent of the location of that interval on the lifted support.

Let $P$ be the periodic primitive with zero mean of $F_d-\overline F_d$ in $\phi$. The same size bounds hold for $P,\partial_Z P$. The corrected variable $\widetilde Z=Z-\varepsilon P/r^2$ satisfies
$$
     |\widetilde Z-Z|\le C_2\varepsilon M_0/r^2,\qquad
     \widetilde Z'=\overline F_d(Z)+O(\varepsilon M_0^2/r^3).          \tag{5}
$$
This follows by differentiating, using the last equation in (4) and $|L|\le C_2 M_0/r$.

### Time spent at small stress

For each fixed length bound and $p>1$, on any interval $I$ of that length or shorter,
$$
                 \int_I r^{-p}\,d\sigma
                         \le C_p M_0^{-1}m^{(1-p)/2}.                  \tag{6}
$$
Partition $I$ into a bounded number of small intervals, each of length at most a fixed $l>0$. On any piece with $r\ge c_1 M_0$ throughout, the result follows from $M_0\ge\sqrt m$. On any other piece choose a point $s_*$ with $r<c_1M_0$. By comparability of $M$ we have $|Y(s_*)|\ge c_2 M_0$ for $c_1$ small enough. Take $l$ so small that $|Y-Y(s_*)|\le c_2 M_0/4$ on the piece. Project $\widetilde\Pi$ onto the direction of $dY(s_*)$, writing the result as $q$. Then by (5)
$$
             q'\le -c_3M_0,\qquad
             |q|\le r+C_2\varepsilon M_0/r^2\le2r
$$
for large indices, since $M_0$ is bounded and $\varepsilon m^{-3/2}\to0$. Changing variable to $q$ bounds the integral by
$$
        \frac1{c_3M_0}\int_{\mathbb R}
                        \min(m^{-p/2},2^p |q|^{-p})\,dq .
$$
This proves (6).

### Uniform comparison on fixed intervals

At an arbitrary initial point let $Z^0$ solve
$$
      (Y^0)'=\gamma\Pi^0,\qquad (\Pi^0)'=-Y^0/3,\qquad Z^0(0)=Z(0),
                                                                         \tag{7}
$$
translating $\sigma$ to start at zero. Integrate (5), apply (6) with $p=3$, and use the fixed Lipschitz bound of the linear mean field. Gronwall's inequality yields
$$
             \sup_I |Z-Z^0|
             \le C_I M_0(\varepsilon/m+|d-1|)=o(\sqrt m)              \tag{8}
$$
uniformly in the initial point. In particular the error is small even compared to the **minor** radius of the oscillator.

## 2. Control of rotation and period

Over every interval of length $\pi/\omega$ the oscillator of (7) avoids zero in its $\Pi^0$ component by (8) and $|\Pi|\ge\sqrt m$. If its two initial vectors were dependent, this component would vanish within that interval. Thus $\det(Y,\Pi)$ is nowhere zero. Its sign, constant by continuity, gives the orientation of every comparison oscillator since $\det(\Pi^0,(\Pi^0)')=\det(Y^0,\Pi^0)/3$. By reflecting the plane assume the sign is positive.

Over a full interval of length $\pi/\omega$ the lifted argument of $\Pi^0$ increases by $\pi$, and over any shorter interval it is nondecreasing. By (8) the actual lifted change differs by $o(1)$ uniformly over these intervals. Thus if a period in $\sigma$ contains $q$ full such intervals and a shorter remainder, its turn is at least $q(\pi-o(1))-o(1)$. The assumed bound on $|\alpha|$ bounds the period $\Sigma$ in $\sigma$. It is also bounded away from zero since $r$ is uniformly Lipschitz by (4), with maximum one and minimum tending to zero.

Start at $r=1$. Passing to a subsequence we may take $\Sigma\to\Sigma_0>0$ and take a limit of the initial vectors. By (8) and periodicity of $r$, the limiting oscillator has maximum amplitude one, attained at zero, and minimum zero. Hence its squared amplitude is $\cos^2(\omega\sigma)$ and $\Sigma_0=n\pi/\omega$ for a positive integer $n$. Moreover $\alpha\to n\pi$. Indeed by (8) one may follow the lifted argument of the comparison oscillator over the whole bounded period. Its change in $n$ half revolutions is exactly $n\pi$ and the interval difference of length $o(1)$ is near a maximum of $|\Pi^0|$, where its direction has bounded derivative.

Let $M_*$ be the major semiaxis of $\Pi^0$ and $t$ the ratio of minor to major semiaxes for this comparison oscillator before taking the limit. Then
$$
             M_*=1+o(1),\qquad M_*t=(1+o(1))\sqrt m .                \tag{9}
$$
The minimum of $|\Pi^0|$ is reached inside the actual period since its first minimum tends to $\pi/(2\omega)$, while the endpoints of the period are near maxima. Now apply (8).

## 3. The second correction at nonzero rotation

Use a complex quadratic adapted to the actual generator,
$$
                 \mathcal E_d=c\Pi^2+dY^2 .
$$
It is conserved by $\overline F_d$ exactly. This choice avoids treating a first-order generator perturbation as an error compared with the second-order angle change.

For a function $f=f(x,y,\phi)$ define
$$
 \mathcal D_{\ell,d} f=X_1 f_x+X_2 f_y+(\ell\lambda+2i\mu)f
                            +(UL/2)f_\phi ,
$$
where
$$
 X_1=u-yuL+xvL/2,\quad X_2=-v+xuL+yvL/2,\quad
 \lambda=-vL,\quad\mu=-uL .
$$
These are respectively $x',y',w'/w,\psi'$ by (4). The leading coefficient $f_0=c+dz^2$ satisfies
$$
 \mathcal D_{1,d}f_0=c(-v-2iu)L+2dz(u-iv),\qquad
                 \overline{\mathcal D_{1,d}f_0}=0 .
$$
The mean vanishes since $\overline{v^2}=2/3$, $\overline{u^2}=1/3$, $\overline{uv}=\overline v=0$ and $c=3\gamma$. Choose the periodic zero-mean primitives
$$
        f_{1,\phi}=-\mathcal D_{1,d}f_0,\qquad
        f_{2,\phi}=-\mathcal D_{0,d}f_1.
$$
The second exists because reflection of the fast variable at a zero of $U$ negates $U$, keeps $v,u,L$ and thus negates both $f_1$ and $\mathcal D_{0,d}f_1$. Here and below a bar denotes phase average. The two corrections yield the exact identity
$$
 \begin{aligned}
 \mathcal C_d
   &=e^{2i\psi}(w f_0+\varepsilon f_1+\varepsilon^2 f_2/w),\\
 \mathcal C_d'&=\varepsilon^2 B_d(Z,\phi),\qquad
 B_d=\frac{e^{2i\psi}}{w}\mathcal D_{-1,d}f_2 .
 \end{aligned}                                                        \tag{10}
$$
Each application of $\mathcal D_{\ell,d}$ raises polynomial degree in $x,y$ by at most one. Here $f_1$ is linear, $f_2$ has degree at most two, and $\mathcal D_{-1,d}f_2$ has degree at most three. Their coefficients are smooth periodic functions with smooth dependence on $a,b$. Since $|z|\le C/r$ and $|\partial_Z z|\le C/r^2$ for bounded $|Y|$ and $0<r\le 2$, we have
$$
       |B_d|\le C r^{-5},\qquad
       |\partial_Z B_d|\le C r^{-6},\qquad
       |B_d-B_1|\le C |d-1|r^{-5}.                                  \tag{11}
$$

## 4. Integrating the drift

We start the period at $r=1$ as above, so $M_0$ in (6) is bounded below. We claim
$$
      \int_0^\Sigma B_d(Z,\phi)\,d\sigma
        =\int_0^{n\pi/\omega}\overline B_1(Z^0)\,d\sigma+o(m^{-2}).     \tag{12}
$$
In fact let $J$ be the zero-mean periodic phase primitive of $B_d-\overline B_d$. Its value and slow derivatives obey the first two estimates of (11). Differentiate $\varepsilon J/r^2$ along (4). The derivative equals $B_d-\overline B_d$ up to $O(\varepsilon r^{-8})$, using $|Z'|=O(1)$ and $|L|=O(r^{-1})$. Thus by (6) the integrated error including boundary terms is $O(\varepsilon m^{-7/2})=o(m^{-2})$. Replacing $d$ by $1$ in the mean costs $O(|d-1|m^{-2})$ by (6) with $p=5$. Replacing $Z$ by $Z^0$ costs $o(\sqrt m)\,O(m^{-5/2})$ by (8), the derivative estimate of (11) and (6) with $p=6$. Indeed along the segment joining the two states the stress amplitude is at least $r/2$. Finally the change of upper limit costs $o(1)$ since the amplitude there stays bounded below. This proves (12).

For $d=1$ the zero-mean primitives in (10) are precisely those of [SelectedEccentricity.md, Sections 2 and 3](SelectedEccentricity.md). Formula (9) there is an exact oscillator integral, valid at every $t>0$, with no convergence assertion needed. It gives
$$
 \begin{aligned}
 \int_0^{n\pi/\omega}\overline B_1(Z^0)\,d\sigma
    &=\frac{i n\pi}{2\omega\sqrt c\,M_*^4 t^2}
        \mathcal E_1(Z^0(0))
        \mathscr Q\!\left(\frac{c(1-t^2)^2}{4t^2}\right),\\
 \mathscr Q(q)&=\mathscr Q(0)+\beta q,\qquad
                 \beta=\frac{23}{36}-\frac74\gamma^2>0 .
 \end{aligned}                                                        \tag{13}
$$
Here $|\mathcal E_1(Z^0(0))|=cM_*^2(1-t^2)\to c$. At $r=1$ the initial corrections are $O(\varepsilon)$ and $d\to1$, so $\mathcal C_d(0)/\mathcal E_1(Z^0(0))\to1$.

The support variables repeat and the stress direction turns by $\alpha$. Consequently the left side of (10) integrated over the period is $(e^{2i\alpha}-1)\mathcal C_d(0)$. Combining (9), (12) and (13) gives
$$
                e^{2i\alpha}-1
                 =\left(\frac{i n\pi\sqrt c\,\beta}{8\omega}
                                +o(1)\right)\frac{\varepsilon^2}{m^2}.
$$
Use $\alpha\to n\pi$ and $\sqrt c/\omega=3$ to obtain (3). Every subsequence admits the extraction just used, so the assertion with the nearest integer holds on the original sequence.

## Scope

The proof forces bounded-turn closed profiles with degenerating stress to enter the small absolute stress range in (1). It does not assume that the minimum is reached at macroscopic radius, or assert that the orbit crosses $S=0$ exactly. Passage through the scale $|S|=O(A^{2/3})$ requires additional analysis.
