# Uniform radius asymptotics and a bound on transverse stress

**Lean verification.** [`uniform_radius`](../../SolitonClassification/Remainders/UniformRadius.lean) gives both estimates (1) for a periodic support with unit generator. The formal proof uses the [periodic angular correction](../../SolitonClassification/Remainders/TransverseEnvelope.lean) to bound transverse stress. It then compares the [squared length in a rotating frame](../../SolitonClassification/Remainders/SquareTransport.lean). At a maximum inside the small-stress region, [local point selection](../../SolitonClassification/Remainders/LocalLoad.lean) replaces the limiting frozen-orbit argument below. [Proof index](../Remainders/README.zh.md).

Let a noncircular periodic similarity support have dilation $a>0$, rotation $b$, generator $d=a+ib$ in the complex plane, and similarity center zero. Normalize $a^2+b^2=1$. With the tangent $T$, left normal $N=iT$ and signed curvature $k$, the equation and stress are
$$
 k_{ss}+k^3/2=-dX\cdot N,\qquad S=(k^2/2)T+k_sN,\qquad S_s=-(dX\cdot N)N .
$$
A support period repeats $k,k_s,X\cdot T,X\cdot N$. The reconstructed curve need not close over that period. Put
$$
 A^2=\max|S|,\qquad R=\max|X|,\qquad
 \gamma=\frac1P\int_0^P U^2/2,\qquad D=\sqrt{3\gamma},
$$
where $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$ and $P$ is the oscillator period.

**Theorem.** With absolute constants independent of the support period, winding and minimum stress, for all large $A$ one has
$$
              |R-D A|\le C A^{-1/3},\qquad
       |b|\ \frac{\det(X,S)^2}{|S|}\le C A^2                          \tag{1}
$$
at every point, with quotient zero at a stress zero. In particular the maximum radius in units of $A$ has a universal limit, even if the support passes through more than one stress scale.

We use the estimates $R\asymp A$ and $|b|\le C A^{-2/3}$ from [SmallPitchLimits.md](SmallPitchLimits.md). The first step is to show that if rotation reaches the latter scale, the transverse part of the stress must be small everywhere. This controls the drift of the real oscillator energy. A final comparison at the minor axis gives a squared-amplitude error smaller than the available error for the full position vector.

## Local estimates

Write
$$
 \epsilon=A^{-2},\quad \delta=\epsilon^{1/3},\quad \tau=s/A,\quad
 Y=X/A,\quad W=S/A^2,\quad r=\sqrt{|W|},\quad \Pi=W/r,\quad
 E=r^2+|Y|^2/D^2,\qquad H=\det(Y,\Pi).
$$
Extend $\Pi$ by zero when $W=0$. We have $|b|\le C\delta$, $0\le r\le1$ and $|Y|\le C$. The scalar $H$ is continuous and periodic over any support period. Where $r>0$ use $d\tau/d\sigma=r$, with prime denoting the $\sigma$ derivative except on the oscillator. For $Z=(Y,\Pi)$ the exact equations of [StressGap.md](StressGap.md) are
$$
 \begin{aligned}
 Z'&=F_d(Z,\phi)=\big(\Pi(u-iv),\ \Pi(-v/2-iu)L\big),\\
 \phi'&=r^2/\epsilon+U L/2,\qquad
 L=\operatorname{Re}(dY/\Pi)v+\operatorname{Im}(dY/\Pi)u,\\
 k/A&=rU(\phi),\quad k_s/A^2=r^2v(\phi),\quad u=U^2/2,\quad v=U'(\phi).
 \end{aligned}                                                        \tag{2}
$$
The phase mean is $\overline F_d=(\gamma\Pi,-dY/3)$. In the following local estimates take a fixed upper bound $L_0$ for the $\sigma$ interval length, for instance $2+2\pi/\omega$ with $\omega=\sqrt{\gamma/3}$. Put $M=\sqrt{E}$ at the chosen initial point of the interval, which may be the right or left endpoint. Then $|Z|\asymp M$ throughout by $|Z'|\le C|Z|$. All constants in these estimates are uniform for $r\ge r_0\ge K\delta$ once $K$ exceeds a fixed absolute constant, and do not grow with $K$.

Let $P_F$ be the zero-mean phase primitive of $F_d-\overline F_d$. Since $|P_F|\le CM$, $|\partial_Z P_F|\le CM/r$, $|r'|\le CM$ and $|L|\le CM/r$, the corrected state satisfies
$$
        \widetilde Z=Z-\epsilon P_F/r^2,\qquad
        \widetilde Z'=\overline F_d(Z)+O(\epsilon M^2/r^3).
$$
For every fixed $p>1$,
$$
                    \int r^{-p}\,d\sigma\le C_p M^{-1}r_0^{1-p}.         \tag{3}
$$
To see this, subdivide into a bounded number of pieces of sufficiently small fixed maximum length. On a piece with $r\ge c_0 M$ use $r_0\le M$. Otherwise choose a point where $r<c_0M$, so that $|Y|\ge c_1 M$ there by comparability, for $c_0$ sufficiently small. On the whole short piece the change of $Y$ is at most $c_1M/4$. The projection $q$ of $\widetilde\Pi$ onto the fixed direction of $dY$ at the chosen point satisfies
$$
                   q'\le -c_2 M,\qquad |q|\le2r,
$$
since $\epsilon M/r^3\le C/K^3$. Integrate $\min(r_0^{-p},2^p|q|^{-p})$ in this monotone coordinate to get (3).

Let $Z^0=(Y^0,\Pi^0)$ solve the unrotated oscillator
$$
          (Y^0)'=\gamma\Pi^0,\qquad (\Pi^0)'=-Y^0/3
$$
with the same initial data. Integrating the corrected equation, applying (3) with $p=3$ and using the fixed Lipschitz bound of the linear mean gives
$$
           \sup |Z-Z^0|\le C M(\epsilon/r_0^2+|b|).                     \tag{4}
$$
For an interval of unit length this also gives $\int |Y|^2\,d\sigma\ge c M^2$ for large $A$. Indeed the unrotated oscillator has this lower bound by compactness of normalized initial data and the fact that $Y^0$ cannot vanish throughout an interval unless $Z^0=0$. The right side in (4) is $O(M\delta)$.

We will use two scalar estimates. On the same interval, denoting endpoint differences by $\Delta$ with increasing $\sigma$,
$$
 \begin{split}
 \left|\Delta H+\frac b3\int |Y|^2\,d\sigma\right|
                    &\le C\epsilon M^2/r_0^2,\\
 \left|\Delta E-\frac23\int
       \big((1-a)Y\cdot\Pi-bH\big)\,d\sigma\right|
                    &\le C\epsilon M/r_0 .                             \tag{5}
 \end{split}
$$
For a quadratic scalar $Q$ let $P_Q$ denote the zero-mean phase primitive of $DQ(F_d-\overline F_d)$. Its use in the correction $Q-\epsilon P_Q/r^2$ leaves mean derivative $DQ\,\overline F_d$. For $Q=H$, $|P_Q|\le CM^2$, $|\partial_Z P_Q|\le C M^2/r$ and the derivative error is $O(\epsilon M^3/r^3)$. For $Q=E$ there is an extra factor of $r$ in the size estimate. Indeed
$$
             E'=-r^2 v L+(2/D^2)Y\cdot\big(\Pi(u-iv)\big)
$$
has size $O(Mr)$ and real state derivatives of size $O(M)$, also after subtraction of its phase mean. Thus $|P_E|\le CMr$, $|\partial_Z P_E|\le CM$ and the derivative error is $O(\epsilon M^2/r^2)$. Integrating by (3) and accounting for the endpoint corrections proves (5). The means there use $\det(Y,dY)=b|Y|^2$ and $\Pi\cdot iY=H$.

## Periodicity controls transverse stress

Put $h=\max |H|$. We claim
$$
                         |b|h^2\le C\epsilon .                         \tag{6}
$$
If $h\le K_1\delta$ this follows from $|b|\le C\delta$. Otherwise start at a point attaining $h$, and choose the direction of integration in which the mean drift $-b|Y|^2/3$ would increase $|H|$ there. We may assume $b\ne0$. Stop at the first loss of $|H|\ge h/2$ or after one unit of $\sigma$. Up to that point $r\ge h/(2\sup |Y|)\ge c h$, so (5) applies with $r_0=c h$ for a sufficiently large fixed $K_1$. On each such interval
$$
                  |\Delta H|\le C M^2(|b|+\epsilon/h^2)\le C'\delta .
$$
For $K_1$ sufficiently large this prevents a first loss. The time coordinate continues over the unit interval since $r$ stays bounded below and the support lifts to the entire line. The global maximum of $|H|$ and the first inequality of (5) now imply
$$
              |b|\int |Y|^2\,d\sigma\le C\epsilon M^2/h^2.
$$
Use the unit interval lower bound to obtain (6), which is the second estimate of (1). In particular $|b||H|\le \sqrt{|b|}\sqrt{|b|h^2}\le C\delta^2$. Since $1-a\le b^2$, the second inequality of (5) gives
$$
                    |\Delta E|\le C\delta^2                            \tag{7}
$$
on all intervals in the local estimates.

## Comparing opposite axes

Write $U_0=Y(0)/D$ and $V_0=\Pi(0)$ at a chosen initial point. The comparison oscillator has
$$
  \Pi^0=V_0\cos(\omega\sigma)-U_0\sin(\omega\sigma),\qquad
  Y^0/D=U_0\cos(\omega\sigma)+V_0\sin(\omega\sigma).
$$
Let $s_*\le l_*$ be its two semiaxes in the $\Pi^0$ plane, allowing $s_*=0$. Both vector functions in this display have the same two semiaxes, and $|H(0)|=D l_* s_*$. In the applications below $l_*$ is bounded above and below by positive constants. On any local interval as above the comparison error in (4) is at most $C\delta$. If $s_*$ is larger than a sufficiently large fixed multiple of $\delta$, then $r\ge s_*/2$ on this interval by (4). Now (6) gives $|b|\le C\epsilon/s_*^2$, and reapplying (4) gives the improved error $C\epsilon/s_*^2$. Thus at any comparison endpoint at which either vector has length $s_*$, the **squared** length of the corresponding actual vector is at most
$$
                             s_*^2+C\delta^2 .                          \tag{8}
$$
For $s_*=O(\delta)$ use the first error, and otherwise use $s_*(\epsilon/s_*^2)\le C\delta^2$.

Start first at a maximum $r=1$ and go toward a minimum of $|\Pi^0|$ in at most $\pi/\omega$ time. If $r$ reaches $K\delta$ first, then $|Y|^2/D^2\ge1-C\delta^2$ by (7). Otherwise at the comparison minimum (8) bounds $r^2$ by $s_*^2+C\delta^2\le |U_0|^2+C\delta^2$. Subtract this from (7) with $E(0)=1+|U_0|^2$ to obtain the same lower bound. Here and below $K$ is a sufficiently large fixed absolute constant.

In the other direction, suppose $|Y(0)|\ge c_*>0$ for a fixed absolute $c_*$ and $r(0)\ge2K\delta$. Choose the time direction toward a maximum of $|\Pi^0|$ on a segment where it is nondecreasing, of length at most $\pi/\omega$. For a constant amplitude take the initial point itself. The actual $r$ stays above $K\delta$ on this segment, since before a hypothetical first loss the error in (4) is at most $C\delta$ with $C$ independent of $K$. At its endpoint $|Y^0|/D=s_*$, so (8) gives $|Y|^2/D^2\le s_*^2+C\delta^2\le |V_0|^2+C\delta^2$. Use $r\le1$ and (7) to deduce $|U_0|^2\le1+C\delta^2$.

## A maximum of radius inside the small-stress region

The radius lower bound already proved lets us choose $c_*$ fixed below $D/2$. If $r<2K\delta$ at a maximum of $|Y|$, there is a point at bounded distance in the inner coordinate
$$
                       x=A^{1/3}(s-s_{\max})
$$
where $r\ge2K\delta$. Otherwise along a sequence the scaled stress $S/A^{2/3}$ would be bounded by $4K^2$ on intervals in $x$ exhausting the line. With $k/A^{1/3}$ and $k_s/A^{2/3}$ bounded, the inner equations give compactness on fixed intervals. Indeed the derivatives in $x$ of these two variables are the second variable and the negative half cube of the first minus $dY\cdot N$, respectively, while $T_x=(k/A^{1/3})N$ and $Y_x=\delta^2 T$. The limiting position is a fixed vector $Y_*$ with $|Y_*|\ge D/2$, and $d\to1$. The complete frozen stress $W_f$ has
$$
                   (W_f\cdot Y_*)_x=-(Y_*\cdot N)^2 .
$$
Its projection is bounded and monotone. Every limit by translations to either end has constant projection and hence a constant tangent parallel to $Y_*$. The limiting curvature and its derivative vanish, so both projection limits are zero. The projection must therefore have been constant throughout, impossible at $x=0$ where $Y_*\cdot T=0$ by the original maximum condition.

The point just obtained has $|Y|$ within $O(\delta^2)$ of its maximum since $|Y_x|=\delta^2$. Apply the preceding upper comparison there. Combining the two directions gives $|R/A-D|\le C\delta^2$, as asserted.

All estimates above are analytic. They do not require excluding the critical layer where $|S|$ is of order $A^{2/3}$ or smaller.
