# Classification within a vanishing length excess

The [classification theorem](../../SolitonClassification/NearMinimum/NearMinimumClassification.lean) has been verified in Lean. [Proof guide](../NearMinimum/README.zh.md) · [Revised paper, Part IV](RotatingExpanders.tex)

The proof in the revised paper compares two actual profiles at fixed phase. Sections 2–5 of this earlier note retain the alternative argument using derivatives on a neighborhood. The Lean proof uses the necessary conditions of Section 1 and proves uniqueness directly with normalized differences. The neighborhood estimates are not required for the theorem.

Use the unit-generator normalization and notation of [RotatingRadialWave.md](RotatingRadialWave.md),
$$
    \mathcal D=a\,\mathrm{Id}+bJ,\qquad a>0,\qquad a^2+b^2=1,\qquad
    k_{ss}+k^3/2=F=-\mathcal D X\cdot N,\qquad G=\mathcal D X\cdot T,
    \qquad S=(k^2/2)T+k_sN,\qquad A^2=\max|S|.
$$
Write $D=\sqrt{3\gamma}$, $\Lambda_*=2D(1+1/\gamma)$ and $\omega=\sqrt{\gamma/3}$. The oscillator $U$ starts at its positive maximum, has least period $P$ and $\gamma=\overline{U^2/2}$. We classify the closed periods along sequences satisfying
$$
                  A\to\infty,\qquad L-\Lambda_* A\to0 .               \tag{1}
$$
This is an **absolute** length error. It includes all sequences with bounded above quotient in the [sharp logarithmic estimate](LogarithmicLength.md).

**Theorem.** Up to similarities, including reflections, and arclength reparametrization, there are precisely two families in (1). The large integer label below counts curvature zeros on the oscillating part alone. The cuts separating this part from the radial return are specified in Section 1.

* For each sufficiently large **odd** count there is a unique centrally symmetric rotating expander. It has turning number zero, passes twice through the center, and has one additional curvature zero on the radial part. These are the solutions of [RotatingRadialWave.md](RotatingRadialWave.md).
* For each sufficiently large **even** count there is a unique pure expander with a line reflection. It has absolute turning number one. Rotation vanishes exactly.

Both families consist of primitive curves and attain the sharp logarithmic coefficient in [LogarithmicLength.md](LogarithmicLength.md). More precisely, the two families satisfy (1), and every sequence in (1) belongs to their union from some index onward. Equivalently the classification is exhaustive for all sufficiently large $A$ with $L-\Lambda_* A$ smaller than some fixed positive constant. The equivalence uses the asymptotic lower bound in [LogarithmicLength.md](LogarithmicLength.md) and a contradiction sequence. We do not identify the even label with the number of zeros on the whole curve.

The key to uniqueness is to compare the two oscillating arcs at a prescribed **phase**. Their length in arclength is then an output. This removes the rapid variation of the terminal phase with the scale. We give first derivative estimates through the layer where the stress in the slow variables tends to zero.

## 1. Necessary cuts and the phase label

We use the slow limits, the two departure signs and the proof of the winding restriction in [LogarithmicLength.md](LogarithmicLength.md). After a subsequence and rotation there is a radial part traversed in a direction $E$ at limiting speed one, and a single oscillating traversal in direction $-E$ at limiting speed $\gamma$, both on a diameter of radius $DA$ to leading order. On every closed subinterval strictly inside the radial part in scaled arclength, $T\to E$ uniformly, including the passage near the center. At either end of the radial part we follow the curve **outward** from the center by using forward or reversed arclength, denoted by subscripts $+$ and $-$. The two frozen limits on departure are the unstable orbits of signs $\sigma_+,\sigma_-\in\{1,-1\}$ of Section 1 there.

Mark a point $G=0$ near the midpoint of the radial part and make it the arclength origin. Such a point exists by the sign change in the limit. At any such point $X\to0$ and $k,k_s,F\to0$. To recall the details, if $|X|\to\infty$ there, the local scaling with $R_i=|X|$ in the proof of Section 5 of [LogarithmicLength.md](LogarithmicLength.md) gives $T$ asymptotically parallel to $X$, contradicting $G=0$. For bounded position the same proof gives locally bounded stress. Translation to the point and compactness on every bounded arclength interval give a limit with constant $T$, so $k=k_s=F=0$ in the limit. Also $G=0$ at the origin forces the limiting position there to be zero. Two such marks would then be at distance $o(1)$ by the tangent convergence on the radial interior. This is impossible since $G_s=a-kF\to1$ locally. Thus the mark is unique on any fixed inner portion of the radial part containing its midpoint in the interior.

Take $T(0)=(1,0)$ by rotation. In the two outward orientations, use $s\ge0$ for distance from the mark on each side and put
$$
 \rho=(1+s)^{1/3},\quad t=\tfrac34(\rho^4-1),\quad \nu=\rho^{-4},
 \qquad y=(k/\rho,k_s/\rho^2,F/\rho^3),\quad q=G/\rho^3,\qquad
 l(y)=(y_1+y_2+y_3)/3 .
$$
Fix $\lambda>0$ sufficiently small, independent of the sequence. On both sides cut at the first $|l(y)|=\lambda$ as one travels out from zero. Denote the distances by $R_j$ and the times by $D_j=t(R_j)$ for $j=+,-$. Then
$$
 R_j/(DA)\to1,\quad l(y_j(D_j))=\sigma_j\lambda,\qquad
 \sup_{0\le t\le D_j}\big(|y_j|+|q_j-q_0|\big)\le C\lambda+o(1),
 \qquad q_0=1-\rho^{-3}.                                              \tag{2}
$$
Indeed on bounded $s$ intervals the translated limit is straight. For $s\to\infty$ a positive scaled distance away from the departure we have $X/s\to T(0)$ in the corresponding outward orientation, by uniform tangent convergence. The local argument of Section 5 just cited gives $S/|X|^{2/3}\to0$ and asymptotic alignment with $X$, so $y\to0$, $q\to1$. For points approaching the departure in slow time but an unbounded inner distance before the first large projection mark of Section 1 there, the same conclusions follow from the bounded past stress and the translated straight limits proved there. On bounded inner intervals about that mark the convergence is smooth to the signed unstable branch, with $\rho/(DA)^{1/3}\to1$. The projection estimate in Section 2 of [RotatingRadialWave.md](RotatingRadialWave.md) gives $l_x=l+O(l^3)$ on the incoming tail, and thus a unique transverse first cut for small $\lambda$. The same estimate controls the entire earlier tail by $C\lambda$. These alternatives prove (2) and also show that varying the small fixed cut level preserves the count below.

On the oscillating arc between the cuts, $S$ never vanishes for large indices. On bounded inner pieces this follows from positivity of the frozen projection $h$, then from the outgoing lower bound in Section 2 of [LogarithmicLength.md](LogarithmicLength.md) and the positive slow stress in the interior. On each side use the outward phase
$$
 k=\sigma_j\sqrt{|S|}\,U(\phi_j),\qquad k_s=\sigma_j |S| U'(\phi_j)
$$
starting in $(-P/4,0)$ at the cut. At the same point of the oscillating part the two curvature values are negatives and the two derivatives agree, by reversal. Thus the continuous lifts satisfy
$$
 \phi_++\phi_-=\Phi,\qquad
 \Phi\in
 \begin{cases}
   P\mathbb Z+P/2 &\text{if }\sigma_+=\sigma_-,\\
   P\mathbb Z     &\text{if }\sigma_+=-\sigma_- .
 \end{cases}                                                         \tag{3}
$$
The number of wave zeros is exactly $n=2\Phi/P$. Indeed at the other cut the forward phase belongs to $(\Phi,\Phi+P/4)$, and at every zero level $P/4+jP/2$ the phase derivative is strictly positive. These zeros are all simple.

Put
$$
 w_0(\tau)=(2\tau-\gamma\tau^2)/3,\qquad
 \mathcal B(\tau)=\int_0^\tau\sqrt{w_0(t)}\,dt,\qquad
 \mathcal M(\tau)=\int_0^\tau\frac{(1-\gamma t)^2}{3\sqrt{w_0(t)}}\,dt,
 \qquad \mathcal B_*=\mathcal B(1/\gamma),\quad M_*=\mathcal M(1/\gamma).
$$
On each side $\phi_j/(DA)^2\to\mathcal B(\tau)$ on positive compact subintervals of $0<\tau<2/\gamma$, where $\tau=(s-R_j)/R_j$. This is the phase integration in (12)–(13) of [RotatingRadialWave.md](RotatingRadialWave.md) applied from the cut, using the same small-stress bound as for (6) in [LogarithmicLength.md](LogarithmicLength.md). Thus $\Phi/(DA)^2\to2\mathcal B_*$ and the two phases attain $\Phi/2$ simultaneously near the slow midpoint of the wave. Here the phase is strictly increasing in each outward orientation. Define
$$
   R_*=\sqrt{\Phi/(2\mathcal B_*)},\qquad
   \delta_*=R_*^{-2/3},\qquad
   \alpha_j=R_j/R_*,\qquad B=b/\delta_*,\qquad c=k_+(0).
$$
From (2) and (8) of [LogarithmicLength.md](LogarithmicLength.md), the four unknowns have the limits
$$
      (\alpha_+,\alpha_-,c,B)\longrightarrow
      \left(1,1,0,-\frac{\sigma_++\sigma_-}{2 M_*}C_{\rm f}\right).     \tag{4}
$$

## 2. The two radial boundary problems

Now prescribe $n$ large, $\Phi=nP/2$, signs compatible with (3), and the four parameters in a fixed small neighborhood of (4). The statements on derivatives below concern these four real parameters, keeping $n$ fixed. Use $b=B\delta_*$ and $a=\sqrt{1-b^2}$. Each radial system has equations
$$
 \begin{aligned}
 \dot y_1&=y_2-\nu y_1/3,\qquad
 \dot y_2=y_3-y_1^3/2-2\nu y_2/3,\qquad
 \dot y_3=q y_1-\nu y_3-b\nu,\\
 \dot q&=\nu(a-q)-y_1y_3 .
 \end{aligned}                                                        \tag{5}
$$
Impose
$$
 \begin{gathered}
 q_\pm(0)=0,\qquad y_{+,1}(0)=c,\qquad y_{-,1}(0)=-c,\qquad
 y_{+,2}(0)=y_{-,2}(0),\qquad y_{+,3}(0)=-y_{-,3}(0),\\
                   l(y_j(D_j))=\sigma_j\lambda .
 \end{gathered}                                                        \tag{6}
$$
These are precisely the center reversal conditions and the terminal cuts. The position is reconstructed by $\mathcal D X=GT-FN$, with initial tangents $(1,0)$ and $(-1,0)$.

### Uniform inverse and small solutions

In the two $y$ equations linearized at the straight solution use $q=q_0$, with matrix $M(t)$ as in (5) of [RotatingRadialWave.md](RotatingRadialWave.md). Use the maximum of the two norms $\sup|y_j|/H_j$ with
$$
 H_j(t)=e^{-\mu t}+e^{-\mu(D_j-t)}+\sqrt{\delta_*}\nu(t),
                              \qquad 0<\mu<1/2 .
$$
The inverse is uniformly bounded from the six scalar boundary data in (6) and the two weighted forcing norms to the weighted solution norm. The proof by translation of a normalized maximum is the same as for (5) in that paper, since the weight ratios at displacement $x$ are bounded by $2e^{\mu|x|}+1+4|x|/3$. At interior or terminal points the matrix limit $M_\infty y=(y_2,y_3,y_1)$ has no nonzero admissible homogeneous solution, by its eigenvalues and the terminal functional as there. At bounded distance from the origin take limits on **both** half-lines. They decay and solve $k'''=sk$. Their initial values are zero, their first derivatives agree and their second derivatives are opposites. The sum has zero initial value and second derivative, the difference zero initial value and first derivative. Positivity of the equation excludes a nonzero remaining derivative in either case. This proves the bound and linear solvability follows from the six-dimensional boundary system.

For $q$ solved first as a functional of $y$, (5) gives
$$
 \sup|q-q_0|\le C(b^2+\|y\|_H^2)
$$
and a difference estimate $C(\|y\|_H+\|\tilde y\|_H)\|y-\tilde y\|_H$ since $\int H_j^2\,dt\le C$. The forcing $b\nu$ costs $O(\sqrt{\delta_*})$. The other nonlinear terms in the inverse equation have Lipschitz constant $O(b^2+r^2)$ in a ball of radius $r$. Hence for small fixed $\lambda$, small $|c|$ and large $n$ there is a unique solution in a fixed small ball, with
$$
    \|y\|_H\le C(\lambda+|c|+\sqrt{\delta_*}).                          \tag{7}
$$
Every candidate in (1) belongs to this ball. In fact the linear estimate applied to such a solution costs at most $C(\lambda+|c|+\sqrt{\delta_*})+C(\sup|y|^2+\sup|q-q_0|)\|y\|_H$, and (2) permits absorption. Thus solving (5)–(6) loses no candidates.

### Parameter derivatives and the two ends

On each finite pair of intervals smooth dependence follows from the contraction or the linearized inverse after rescaling by $t/D_j$. At fixed $t/D_j$ each first parameter derivative satisfies
$$
              |\partial y_j|\le C H_j,\qquad |\partial q_j|\le C .    \tag{8}
$$
Here are details to control the increasing intervals. Write $\kappa=\partial D_j/D_j=O(1)$. For a system $\dot z=f(t,z)$ the differentiated equation in the original $t$ variable has the extra term $\kappa(f+t f_t)$, in addition to the state and explicit parameter derivatives. In the $q$ equation the extra term is $\kappa[(\nu+t\dot\nu)(a-q)-y_1y_3]$, with $\nu+t\dot\nu=\nu^2$. Solve with the factor from $-\nu\,\partial q$. The terms just displayed have bounded integrals, the term $(\partial a)\nu$ costs at most $|\partial a|$, and the $y$ derivatives cost $C\|y\|_H\|\partial y\|_H$. Thus
$$
        \sup|\partial q|\le C+C\|y\|_H\|\partial y\|_H.
$$
For $y$ the extra terms cost $O(1)$ in the weighted norm, using $|t\dot\nu|\le\nu$ and (7). The remaining linearized perturbations cost at most $C(\sup|q-q_0|+\|y\|_H^2)\|\partial y\|_H+C\|y\|_H\sup|\partial q|$. The differentiated boundary data are bounded. Absorption proves (8).

At fixed initial $t$ the two solutions converge with first derivatives on compact intervals to the small decaying pair on the two half-lines with $a=1,b=0$ and the initial data relations (6). To see this, (7)–(8) give compactness of the solutions and their first derivatives by their differential equations. Derivatives at fixed $t$ are obtained by subtracting $\kappa t\dot z$, so their limits in the $y$ variables decay at least as fast as $C(1+t)e^{-\mu t}$. The small decaying pair and the bounded decaying linearized solutions are unique. Indeed the same half-line linear estimate for weights $e^{-\mu t/2}$ follows by the normalized maximum argument, with only the initial and whole-line cases, and the small perturbations can again be absorbed. For this argument the $q$ variables are determined by their zero initial data. Thus all subsequential limits agree. This compactness argument applies also along converging parameter sequences, giving locally uniform convergence with first derivatives.

Changing $y\mapsto-y$ on both sides and exchanging the two sides in the limiting equations shows $y_-=-y_+$ and $q_-=q_+$. Write
$$
                \Theta(c)=\int_0^\infty y_{+,1}^{\rm lim}(t)\,dt .
$$
The derivative bound just proved allows differentiation under the integral. At $c=0$ the derivative of the physical curvature on the positive side solves $k'''=sk$, $k(0)=1$, $k_s(0)=0$ and decays. It is $f(s)/f(0)$ with $f(s)=\int_{\mathbb R}e^{-\xi^4/4}\cos(s\xi)\,d\xi$ as in (7) of [RadialWave.md](RadialWave.md). Since $y_1\,dt=k\,ds$, we have $\Theta(0)=0$, $\Theta'(0)=\pi/f(0)>0$.

At any fixed fraction $0<t/D_j<1$, the tangent converges with its first derivatives to
$$
              E_+(c)=e^{i\Theta(c)},\qquad
              E_-(c)=-e^{-i\Theta(c)} .                               \tag{9}
$$
Indeed the real angle change integrates $y_1$. At fixed fraction its derivative integrates $\partial y_1+\kappa y_1$ in the original $t$ variable. In the initial limit the extra contribution due to rescaling is $\kappa (t y_1^{\rm lim})'$ and has zero full integral. The omitted tails are uniformly small by (7)–(8) and $\sqrt{\delta_*}\int_0^{D_j}\nu\,dt=o(1)$. The tangent derivatives at fixed fractions are bounded all the way to the ends by the same estimates. It follows that $X(R_j)/R_j\to E_j(c)$ with first derivatives. Indeed in the position integral in $z=t/D_j$ the density $D_j/(\rho R_j)$ and its first derivatives are bounded by $C z^{-1/4}$, the density has integral one, and $X(0)/R_j$ and its derivatives tend to zero.

In the terminal coordinate $x=R_j^{1/3}(s-R_j)$ the rescaled data
$$
          (k/R_j^{1/3},k_s/R_j^{2/3},F/R_j,G/R_j)
$$
converge with first derivatives on bounded $x$ intervals to the signed frozen unstable branch cut at $l=\sigma_j\lambda$. Here the limiting scalar data do not depend on the four parameters. To verify this first work at $t=D_j+\xi$, $\xi\le0$ fixed. The parameter derivative at fixed $\xi$ is the one in (8) minus $\kappa \xi\dot z$ for each state variable $z$. Thus the $y$ derivatives have limiting bounds $C(1+|\xi|)e^{\mu\xi}$ and compactness on bounded negative intervals. The limiting position divided by $R_j$ is $E_j(c)$ with first derivatives also here, by the preceding position integral and the bounded terminal displacement in $t$. Hence the limiting relation $f^2+g^2=1$ of the frozen scalar coordinates holds also on differentiation, since $F^2+G^2=|X|^2$. The limiting scalar derivatives therefore solve the homogeneous linearization of the small past problem with zero terminal $l$ and $g=\sqrt{1-f^2}$. The two projection kernels of Section 2 of [RotatingRadialWave.md](RotatingRadialWave.md) imply they vanish. The conversion $t-D_j=x+o(1)$ and $\rho/R_j^{1/3}=1+o(1)$ is valid with first derivatives on bounded $x$ intervals. Ordinary smooth dependence in the inner equations gives the result also on bounded positive intervals. The vector data converge with the rotation (9) because $\mathcal D X=GT-FN$.

## 3. Differentiating the wave map at fixed phase

Suppress the side index. Set $R=\alpha R_*$, $\epsilon=R_*^{-2}$, $\delta_R=R^{-2/3}$ and use the outward orientation. As in Section 4 of [RotatingRadialWave.md](RotatingRadialWave.md), put
$$
  Y=X/R,\quad w=|S|/R^2,\quad e=S/|S|,\quad
  \eta=Y\cdot e,\quad \zeta=Y\cdot Je,\quad I=\sqrt w\,\zeta .
$$
In this section $U_\sigma=\sigma U(\phi)$ denotes the signed oscillator value,  $v=\sigma U'(\phi)$, $u=U^2/2$, and
$$
 T=ue-vJe,\quad N=ve+uJe,\quad p=\mathcal D Y\cdot N,\qquad
 \ell=(w/\delta_R^2)^{3/2},\quad g=(1+U_\sigma p/(2\ell))^{-1}.
$$
We prove at the terminal phase $\phi=\Phi/2=\mathcal B_*/\epsilon$ the following convergence **with first derivatives in all four parameters**:
$$
 \begin{aligned}
  w&\to w_0(\tau_\alpha),\quad \eta\to \gamma\tau_\alpha-1,\quad
        e\to-E_j(c),\\
  I/\delta_R&\to \sigma C_{\rm f}
                  +B\alpha^{2/3}\mathcal M(\tau_\alpha),
      \qquad \mathcal B(\tau_\alpha)=\mathcal B_*/\alpha^2 .
 \end{aligned}                                                        \tag{10}
$$
The last equation uses the unique $\tau_\alpha$ near $1/\gamma$. Throughout we may shrink the fixed parameter neighborhood.

For convergence without derivatives the argument of (13) of [RotatingRadialWave.md](RotatingRadialWave.md) applies from the cut. The incoming data there have just been proved, with the fixed radial vector replaced by $E_j(c)$ and the frozen orbit reflected for the negative sign. The proof uses only bounded $|b|/\delta_R$ and the exact signed drift (14) there. The limiting phase equation gives $\epsilon\phi\to\alpha^2\mathcal B(\tau)$, with $\tau=(s-R)/R$. In particular the terminal phase is attained in the region of strictly increasing phase.

### Equations and starting data

From now on take a large fixed positive phase $\phi_1$ on the departing oscillation as the initial point for the phase equations. On the frozen solution the phase becomes strictly increasing and unbounded, with derivative comparable to $\sqrt{A_f}$ and $A_f$ comparable to inner time for large positive times by the projection bounds. Thus for sufficiently large fixed $\phi_1$ this point is unambiguous and transverse, and its data converge with first derivatives by Section 2. The actual phase stays increasing from there through the terminal point by (12) and the outgoing lower bound in [RotatingRadialWave.md](RotatingRadialWave.md).

A prime in the next formulas denotes differentiation in $\phi$. Directly from the phase equations,
$$
     \ell'=-3pvg/2,\qquad
     Y'=\delta_R^2 T g/\ell^{1/3},\qquad e'=-pu g Je/\ell .             \tag{11}
$$
Write $P_1$ for the polynomial in the transverse corrector of [RotatingRadialWave.md](RotatingRadialWave.md), with signed oscillator variables,
$$
 P_1=\frac{U_\sigma^3}6(A_1\eta-B_1\zeta/2)
     -\frac{U_\sigma v}3(B_1\eta+A_1\zeta/2)-wU_\sigma,\qquad
       A_1=a\eta-b\zeta,\quad B_1=b\eta+a\zeta.
$$
Set
$$
             J_0=I/\delta_R=\ell^{1/3}\zeta,\qquad
             J_c=J_0-P_1/\ell^{2/3}.
$$
Then
$$
             J_c'=\frac{b|Y|^2}{3\ell^{2/3}}+
                      \ell^{-5/3}\mathcal R .                         \tag{12}
$$
Here $\mathcal R$ is a smooth periodic function of phase and a smooth function of $Y,e,w,1/\ell,a,b$ on the compact range in use, with bounded derivatives. Indeed (14) of the same paper gives $J_0'=\ell^{-2/3}g[(P_1)_\phi+b|Y|^2/3]$, where the partial derivative keeps the slow variables fixed. Since $\ell(g-1)=-U_\sigma p g/2$, $\ell Y'=wTg$, $\ell e'=-pu g Je$ and $\ell w'=2w\ell'/3$, differentiation gives (12) with the stated regularity.

At $\phi_1$ we have $\ell_1\asymp\phi_1$, $Y_1\to E_j(c)$, $\ell_1$ tends to the corresponding frozen $A_f^{3/2}$, and $J_{c,1}$ tends to the signed frozen corrected value at that phase. All these convergences hold in first derivatives as well, so $\partial\ell_1,\partial J_{c,1}\to0$ for fixed $\phi_1$. As $\phi_1\to\infty$ the limiting corrected value tends to $\sigma C_{\rm f}$.

### Uniform estimates at small slow time

For $\phi_1\le\phi\le h_0/\epsilon$, with $h_0>0$ sufficiently small, we have
$$
               \ell\asymp\phi,\qquad |J_0|\le C,\qquad \eta<-1/2 .      \tag{13}
$$
The constants are independent of large fixed $\phi_1$ once $n$ is large enough depending on it. To see this, start the small-stress argument of (15) in [RotatingRadialWave.md](RotatingRadialWave.md) at $\phi_1$. It gives $w\asymp w_1+\tau-\tau_1$, by the lower bound there and the bounded arclength derivative in $\tau$. Integrating the phase speed comparable to $R^2\sqrt w$ gives $\ell\asymp\phi$ since $\ell_1\asymp\phi_1$. The integrated transverse bound divided by $\delta_R$ is at most $|J_0(\phi_1)|+C/\ell_1^{2/3}+C|b|\sqrt w/\delta_R$, which is uniformly bounded by the frozen limit and the parameter range. This proves (13).

For a first parameter derivative at fixed $\phi$ take suprema over the indicated interval,
$$
    U_0=\sup|\partial Y|,\quad V_0=\sup|\partial\ell|/\ell,\quad
                W_0=\sup|\partial J_c|,\qquad Z_0=1+U_0+V_0+W_0 .
$$
Because $\eta<-1/2$, the direction $e$ is a smooth function of $Y,\zeta$ on this range. Differentiating $\zeta=\ell^{-1/3}J_c+P_1/\ell$ and using $|\partial w|\le Cw(1+V_0)$ gives
$$
         |\partial\zeta|\le C\ell^{-1/3} Z_0,\qquad
         |\partial e|\le C(U_0+\ell^{-1/3} Z_0).
$$
In the first bound the term $C|\partial e|/\ell$ is absorbed by taking $\phi_1$ large. Now differentiate (11)–(12). Since $|\partial b|\le\delta_*$, $|\partial a|\le C\delta_*^2$ and $|\partial g|\le C Z_0/\ell$, integration gives
$$
 \begin{aligned}
 \sup|\partial Y-\partial Y_1|&\le C h_0^{2/3} Z_0,\\
 \sup|\partial J_c-\partial J_{c,1}|&\le
                  C(h_0^{1/3}+\phi_1^{-2/3})Z_0,\\
 V_0&\le C\left(|\partial\ell_1|/\ell_1+
                   U_0+\delta_*+\phi_1^{-1/3}Z_0\right).
 \end{aligned}                                                        \tag{14}
$$
For the first two lines the integrands are bounded by $C\delta_*^2\phi^{-1/3} Z_0$ and $C(\delta_*\phi^{-2/3}+\phi^{-5/3})Z_0$ respectively. For the third line $|\partial\ell'|\le C(U_0+\delta_*+\phi^{-1/3}Z_0)$ and we divide the integrated estimate by $\ell\asymp\phi$. Substituting the first bound into the third, then choosing $h_0$ small and $\phi_1$ large, bounds $Z_0$ uniformly. This argument also holds on every shorter such interval.

### Passing the derivatives through the slow limit

Set $h=\epsilon\phi$, $L_1=\epsilon\ell=\alpha^2 w^{3/2}$. At any fixed small $h>0$ the estimates just proved give uniform bounds on all derivatives of first order, with $|\partial L_1|\le Ch$ and $L_1\asymp h$. On compact intervals away from zero through $h=\mathcal B_*$, $L_1$ is bounded below by the already proved convergence without derivatives. The equations in $h$ and their parameter derivatives now give compactness on all these intervals by the linear variational equation and Gronwall's inequality. In this coordinate the equations read
$$
 \begin{aligned}
 (L_1)_h&=-3pvg/2,\quad Y_h=\alpha^{-4/3}Tg/L_1^{1/3},\quad
 e_h=-pu g Je/L_1,\\
 (J_c)_h&= B|Y|^2/(3L_1^{2/3})+\epsilon^{2/3}\mathcal R/L_1^{5/3}.
 \end{aligned}
$$
The fast argument $h/\epsilon$ is independent of all four parameters. Hence the limiting first derivatives solve the differentiated averaged equations
$$
 (L_1)_h=-\eta,\quad Y_h=\gamma\alpha^{-4/3}e/L_1^{1/3},\quad
 e_h=-\zeta Je/(3L_1),\quad (J_c)_h=B|Y|^2/(3L_1^{2/3}).               \tag{15}
$$
Indeed $a\to1,b\to0,g\to1$ with first derivatives on such compact intervals. For the mean-zero terms use periodic phase primitives and integrate by parts with factor $\epsilon$, also in the differentiated system whose slow variables include the bounded first derivatives. Their $h$ derivatives are bounded by the same equations. The phase means here use $\overline{uv}=\bar v=0$, $\overline{v^2}=2/3$, $\overline{u^2}=1/3$.

In these limits $\zeta$ and its parameter derivatives vanish because $\zeta=\ell^{-1/3}J_c+P_1/\ell$. In particular $e$ and its derivatives are constant in (15). Their limiting values at $h=0$ are $-E_j(c)$ and its derivatives, by $\eta<0$ near zero and (14). More precisely, apply (14) with $h_0=h$, take $n\to\infty$ and then $\phi_1\to\infty$. The limiting derivatives of $Y,J_c$ tend at zero to $\partial E_j(c),0$, respectively. The limiting value of $J_c$ there is $\sigma C_{\rm f}$ by the same integrable estimate in (12).

These conditions determine the derivatives uniquely despite the singular initial value $L_1=0$. For differences of two possible derivative limits the $e$ difference is zero. The $L_1$ difference is bounded at time $h$ by $h$ times the supremum of the $Y$ difference up to $h$. The $Y$ difference consequently has supremum bounded by $C\int_0^h t^{-4/3}t\,dt$ times that same supremum, since $L_1\asymp h$. For small $h$ the factor is less than one. The last equation then determines the $J_c$ derivative uniquely and ordinary uniqueness continues all derivatives. The explicit slow solution
$$
 \begin{aligned}
 \alpha^2\mathcal B(\tau)&=h,\qquad L_1=\alpha^2 w_0(\tau)^{3/2},
   \qquad Y=(1-\gamma\tau)E_j(c),\quad e=-E_j(c),\\
 J_c&=\sigma C_{\rm f}+B\alpha^{2/3}\mathcal M(\tau)
 \end{aligned}
$$
satisfies precisely these conditions and so do its derivatives, by differentiation for $h>0$ and $\mathcal B(\tau)\asymp \tau^{3/2}$ near zero. Thus the limiting derivatives are the derivatives of the explicit solution. Since $J_0-J_c=P_1/\ell^{2/3}$ and its derivatives tend to zero at the terminal phase, (10) follows. The proof allows arbitrary converging parameter sequences, so the convergence is uniform on smaller closed neighborhoods.

## 4. Closing equations and uniqueness

Evaluate both sides at $\phi=\Phi/2$ and use their own scales $R_j$. Define the four functions
$$
 \begin{aligned}
  f_1 &= \alpha_+^2 w_+-\alpha_-^2 w_-,\\
  f_2 &= \alpha_+\eta_+ +\alpha_-\eta_-,\\
  f_3 &= \alpha_+^{4/3}(I_+/\delta_{R_+})
                    +\alpha_-^{4/3}(I_-/\delta_{R_-}),\\
  f_4 &= \arg\big(e_+/(-e_-)\big),
 \end{aligned}                                                        \tag{16}
$$
using the angle near zero. Their simultaneous vanishing gives exactly the matching conditions. The first and fourth say that the two physical stresses are opposite. The second equates the positions along the common axis. Since $I_j/\delta_{R_j}=\sqrt{|S_j|}(X_j\cdot Je_j)/R_j^{4/3}$, the third equates the transverse positions. Also by (3), if the signs agree then $U(\Phi/2)=0$, while if they differ $U'(\Phi/2)=0$. Thus at equal stress amplitudes the two curvatures are opposite and their derivatives equal. The tangent formula $T=ue-vJe$ now gives opposite tangents and (2) of [RotatingRadialWave.md](RotatingRadialWave.md) gives a smooth join by uniqueness, after reversing the negative side. At the original mark (6) already gives the required join.

By (10), (16) converges in first derivatives and values to the system obtained by the substitutions
$$
 \begin{aligned}
   w_j &\mapsto w_0(\tau_{\alpha_j}),&
   \eta_j&\mapsto\gamma\tau_{\alpha_j}-1,\\
   I_j/\delta_{R_j}&\mapsto \sigma_j C_{\rm f}
                       +B\alpha_j^{2/3}\mathcal M(\tau_{\alpha_j}),&
   f_4&\mapsto 2\Theta(c).
 \end{aligned}
$$
This system has the root (4). The derivatives of the first two rows in $\alpha_+,\alpha_-$ there are
$$
     \frac{2}{3\gamma}(1,-1),\qquad
       -\frac{2\gamma\mathcal B_*}{\sqrt{w_0(1/\gamma)}}(1,1).
$$
The first two rows use no other variables. The third has derivative $2M_*$ in $B$, the fourth depends only on $c$ with derivative $2\Theta'(0)>0$. The Jacobian is invertible. On a sufficiently small fixed closed ball about (4), for large $n$, subtracting the function (16) multiplied by the inverse limiting Jacobian at the root is a contraction of the parameter vector into the ball. Indeed its derivative norm is less than $1/2$, and the center displacement tends to zero. This proves existence and uniqueness for each sign choice and each sufficiently large compatible count, with parameters tending to (4). The input cuts of any sequence in (1) lie in these balls by Section 1.

### Exact symmetries

The ball can be chosen invariant under the following transformations, acting on the reconstructed profiles with $T(0)=(1,0)$.

* If the signs agree, $X(s)\mapsto-X(-s)$ exchanges $\alpha_+,\alpha_-$ and sends $c$ to $-c$, keeping $B$ unchanged. It exchanges the two signed cuts and their wave maps. Thus the transformed solution is the same root of (16). In particular $c=0$ and $F(0)=0$, so both marks, at the initial and terminal joins, are at the origin. At the terminal join this also follows directly from the equality of the transformed curve, since central reversal fixes that parameter and $X$ is odd there. Hence the solution is centrally symmetric. The sign pair $(+,+)$ is obtained by the construction of [RotatingRadialWave.md](RotatingRadialWave.md), whose odd wave count is $2m+1$ for terminal phase $P/4+mP/2$. Indeed those solutions satisfy (1) by [LogarithmicLength.md](LogarithmicLength.md), and their radial cut is the first prescribed one by the estimates of Sections 1–2 of their construction, taking the same small $\lambda$. Equivalently the signed cuts can be moved within their positive unstable tails without passing a zero. Uniqueness identifies the solutions, including the exact count on the radial part. Reflection changes the sign pair to $(-,-)$.
* If the signs differ, take $X(s)\mapsto QX(-s)$, with $Q$ reflection in the vertical axis. It exchanges $\alpha_+,\alpha_-$, keeps $c$ unchanged and sends $B$ to $-B$. The signs are exchanged and negated, hence unchanged as an ordered pair. The phase convention is preserved since each normalized curvature and its normalized derivative are taken with the new branch sign. Thus it also gives the same root of (16). Therefore $b=0$ exactly and the profile has the stated reflection. The two opposite sign pairs are exchanged by a reflection preserving the initial tangent.

In these symmetry arguments the marked initial conditions and the full two radial problems transform as stated, so uniqueness of the small radial solution ensures equality for the given parameters. Rotations, translations of the original similarity center and arclength shifts only change coordinates. For a noncircular closed immersion the similarity generator is unique in a given scale. Indeed two generators differ by an affine infinitesimal similarity tangent along the curve. Its linear dilation coefficient vanishes by integrating the tangent projection of its derivative over arclength, since a tangential field $hT$ gives the integral of $h_s$. A nonzero remaining rotation forces a circle and a nonzero translation forces a line. Thus the unit-generator scale and center used for the count are intrinsic. The unique central radial mark described in Section 1 and its two first cuts give the same wave count under a change of orientation or a reflection.

## 5. The constructed periods meet the length hypothesis

For completeness this last step verifies (1) also for the even counts. Their parameters tend to (4), so $c\to0$ and $R_j/R_*\to1$. The radial arcs have the straight limit on the scale $R_*$ by (7) and the position integral in Section 2, with $S/R_*^2\to0$. By the slow limit in Section 3 each wave half has scaled length tending to $1/\gamma$ and maximum $w$ tending to $1/(3\gamma)$. Hence $A/R_*\to1/D$, $L/A\to\Lambda_*$. Formula (7) of [LogarithmicLength.md](LogarithmicLength.md) from both ends gives total turning number $(\sigma_+-\sigma_-)/2=\pm1$, since the remaining radial tangent change tends to zero by (7) of the present paper and $c\to0$. This proves primitivity.

Apply Section 3 of [LogarithmicLength.md](LogarithmicLength.md) to the comparison arc about the stress maximum. Its physical length is $2A/\omega+O(A^{-1/3}\log A)$. The endpoints are within $O(A^{-1/3})$ in arclength of the two constructed cuts. Indeed, exactly as in Section 4 there, $\sqrt{|S|}/A\le C\delta$ on both radial parts by (7), where $\delta=A^{-2/3}$. The comparison endpoints have $\sqrt{|S|}/A$ between $K\delta/3$ and $C_K\delta$ for a sufficiently large fixed $K$, and each half of the comparison arc extends asymptotically to the corresponding end of the slow diameter. The outgoing estimate $w\ge c_1(\tau-\tau_1)$, $\tau_1=O(R_j^{-4/3})$, bounds the remaining distance to each cut.

### Central curvature and the logarithmic coefficient

The signs differ, so $b=0$. For the radial boundary problem keep $B=0$, allow the other three parameters to vary in the same neighborhood, and set $D_{\min}=\min(D_+,D_-)$. In (7) one can drop $\sqrt{\delta_*}\nu$ from both weights and $\sqrt{\delta_*}$ from the right hand side. This follows by the same inverse estimate with no fixed forcing, and uniqueness in the original small ball. Thus $|y_j(3D_j/4)|\le C e^{-\mu D_j/4}$. Apply the inverse again on the two shorter intervals $[0,3D_j/4]$, retaining the actual terminal data $l(y_j(3D_j/4))$. The linear bound uses only the two endpoint exponentials on each shorter interval. Since the original suprema of $|y_j|^2+|q_j-q_0|$ are small, the perturbations are absorbed as in (7). It follows that
$$
 |y_j(t)|\le C\big(|c|+e^{-\mu D_{\min}/4}\big)
        \big(e^{-\mu t}+e^{-\mu(3D_j/4-t)}\big),\qquad 0\le t\le3D_j/4.
                                                                         \tag{17}
$$
Write $\theta_j^0$ for the real tangent angle at $t=D_j/2$ in each outward orientation, using initial angles $0$ and $\pi$. By (17), at $c=0$ the difference $\Delta=\theta_+^0-(\theta_-^0-\pi)$ is $O(e^{-\mu D_{\min}/4})$ for fixed $\alpha_+,\alpha_-$. Its derivative with respect to $c$ tends uniformly to $2\Theta'(c)$ by (9) and its proof. This derivative is bounded below by a positive constant on the small neighborhood. Consequently
$$
                 |c|\le C\big(|\Delta|+e^{-\mu D_{\min}/4}\big).        \tag{18}
$$

We apply this inequality to the closed solutions. To compare the two radial directions use the position estimate in Section 2 of [ClosedPeriodRemainders.md](ClosedPeriodRemainders.md). In coordinates where $S/|S|=1$ at the chosen maximum, let $X/(DA)=u_0+iv_0$ there. Both $u_0$ and $v_0$ are $O(\delta)$ by Section 3 of [LogarithmicLength.md](LogarithmicLength.md). Since $b=0$, at the endpoints $x=\pm q$ of the comparison arc, $q=\pi/2-K\delta$, we have
$$
 \frac{X(\pm q)}{DA}=(u_0+iv_0)\cos q\ \pm\sin q+O(\delta^2)
                           =\pm1+O(\delta^2).                         \tag{19}
$$
The two radial cuts satisfy these same position estimates with the corresponding signs, since their physical distances to the comparison endpoints are $O(A^{-1/3})$.

Let $E_j^0$ be the unit tangent with angle $\theta_j^0$ in the original coordinates. Then
$$
       |X_j(R_j)-R_j E_j^0|\le C(|c|+A^{-1/3}).                        \tag{20}
$$
Indeed $|X(0)|=|F(0)|\le C(|c|+e^{-\mu D_{\min}/4})$ by (17). On the first half in $t$, integrating (17) from $t$ to $D_j/2$ gives
$$
 |\theta_j(t)-\theta_j^0|\le C(|c|+e^{-\mu D_{\min}/4})
             (e^{-\mu t}+e^{-\mu D_j/4}),\qquad 0\le t\le D_j/2 .
$$
On the second half the original weight gives $|\theta_j(t)-\theta_j^0|\le C(e^{-\mu D_j/2}+e^{-\mu(D_j-t)})$. With $ds/dt=1/\rho$ this costs $O(A^{-1/3})$ in the integral of the absolute angle difference, whereas the first half costs $O(|c|+e^{-\mu D_{\min}/4})$. These estimates prove (20).

By (19) the directions from the origin to the two cuts are opposite up to $O(\delta^2)$. Using (20), $R_j\asymp A$ and $\Delta\to0$ yields
$$
             |\Delta|\le C(\delta^2+|c|/A),\qquad |c|\le C\delta^2
$$
by (18) and absorption. Thus each radial arc has projection loss $O(A^{-1/3})$ onto its own constant direction by (20). The two constant directions after reversal differ by $O(\delta^2)$, costing at most $O(A\delta^2)=O(A^{-1/3})$ even by the triangle inequality. The two extra pieces adjoining the comparison endpoints also cost $O(A^{-1/3})$. It follows that the entire complementary arc has length at most its chord length plus $O(A^{-1/3})$. Its chord is $2DA+O(A^{-1/3})$ by (19).

Combining this with (13) of [LogarithmicLength.md](LogarithmicLength.md) proves (1) and yields for the even family
$$
        \frac{L-\Lambda_* A}{A^{-1/3}\log A}
          \longrightarrow \frac{2D^{2/3}C_{\rm f}^2}{3\omega}.
$$
The odd family has the same limit by Section 4 of that paper. This completes the classification.
