# No extra shapes for one half revolution of the limiting ellipse

**Research manuscript.** This is a proposed result for a restricted class of similarity profiles. The verification note below separates the written argument from its formal components.

We use [the three mirror shapes](ThreeShapes.md), [the corrected coordinates](MirrorDefect.md), [the complex angle strip](ComplexStrip.md) and [the inner scattering calculation](InnerScattering.md). The latter uses the [integer certificate](verify_inner_modes.py) and its [error analysis](InnerObstruction.md). All other estimates in this proof are analytic. We only use the first harmonic for a **single** passage through the upper singular region of the limiting complex orbit.

**Theorem.** Fix $0<\delta<t_*^2$. For primitive closed profiles of turning number one, sufficiently large maximum stress $A^2$, and $\min |S|\ge\delta A^2$, suppose that the number of inflections is divisible by four. Then the profile has a mirror symmetry and is a pure expander. For each sufficiently large $m$ there are exactly three shapes in this range with $4m$ inflections. They are the three shapes of [ThreeShapes.md](ThreeShapes.md) with $N=1$, $M=2m$. The same conclusion holds under $\min|S|>K A^{2/3}$ for sufficiently large fixed $K$, by [StressGap.md](StressGap.md).

The orientation is chosen to give positive turning. The generator is normalized by $a^2+b^2=1$, $a>0$, and equivalence allows plane similarities, reflections and reparametrization. The short family with circular limit is already classified without any symmetry hypothesis. For every other possibility the exact period result in Section 2 of [ThreeShapes.md](ThreeShapes.md) gives a least support period with phase advance $mP$ and lifted turn $\pi$. Thus $n=1$ in the notation of [MirrorDefect.md](MirrorDefect.md). We prove that at most two shapes of this latter kind are possible. Since two mirror shapes are already known, this proves the assertions.

The proof uses an additional choice of coordinates near the initial section. In those coordinates the **unadjusted** return error is exactly periodic in the choice of section. We can therefore estimate its first Fourier coefficients before solving any closure conditions. This avoids continuing an implicitly solved shape all the way to the singular scale.

## 1. Regular coordinates and a local translation chart

Use Section 1 of [MirrorDefect.md](MirrorDefect.md), including the real analytic coordinates $(\alpha,e,j,\vartheta)$ at a fast section $\phi=0\bmod P$, and put
$$
 \varepsilon=\frac1{mP},\qquad \Delta=P\varepsilon=\frac1m,\qquad
 h=\varepsilon\phi,\qquad b=\varepsilon^2\beta,\qquad
 \Omega(e)=\frac{2\omega}{e}.
$$
We use $h$ starting at zero. The uncorrected oscillator invariants are $E,J$, and $e,j$ are their two-order corrections. The axis angle $\vartheta$ is corrected in the same sense. In local lifts put
$$
      s=\alpha/\Omega(e),\qquad
      E_*=\frac{2\omega}{\pi},\qquad J_*=\frac{\sqrt c\, E_* t_*}{1+t_*^2},
      \qquad y_*=\frac{\rho_*}{\pi}>0 .
$$
The quantities $c=3\gamma,\ \omega=\sqrt{\gamma/3}$ come from the unit oscillator. The value $\rho_*=\operatorname{atanh}t_*-t_* /(1+t_*^2)$ is the height of the upper singularity in the $\alpha$ coordinate. The $s$ here is a local time coordinate and is different from the mean label in [MirrorDefect.md](MirrorDefect.md).

Let $F$ be the exact map from one fast section to the next, in these coordinates on an initial chart. We use it near the vertical segment
$$
              \operatorname{Re}s=0,\qquad
              |\operatorname{Im}s|\le y_*+\eta
$$
for some small fixed $\eta>0$, with $(e,j,\beta)$ near $(E_*,J_*,0)$. The axis angle is a cyclic variable. These are regular charts even a little beyond $y_*$ on this vertical segment. Indeed $\alpha=\xi+\eta_t\sin(2\xi)/2$, $\eta_t=(1-t^2)/(1+t^2)$, maps the imaginary $\xi$ axis onto the imaginary $\alpha$ axis with positive derivative and $w\ne0$. The inverse is regular on a neighbourhood of any compact part. This is the branch of [ComplexStrip.md](ComplexStrip.md). All functions of complex initial conditions are continuations in real-coordinate variables, as there.

Uniformly on a fixed neighbourhood of the segment,
$$
        F(s,e,j,\vartheta)=(s+\Delta,e,j,\vartheta)+D(s,e,j)
   \quad\text{with}\quad
        D_s=O(\varepsilon^2),\qquad D_{e,j,\vartheta}=O(\varepsilon^3). \tag{1}
$$
Subscripts on a vector here specify components. The action and angle estimates follow by integrating (4) of [MirrorDefect.md](MirrorDefect.md) for one fast period, of slow length $\Delta$. For $s$ the leading field at a constant state has mean one in $h$, and the state changes by $O(\varepsilon)$ on this step. The denominator in $h$ is $w+O(\varepsilon)$, proving (1). Estimates for any fixed number of derivatives hold on smaller sets by Cauchy's formula.

We give details of a useful holomorphic chart $K$ on a fixed smaller rectangle, including the segment up to height $y_*+\eta/2$. In the chart variables $s,e,j,\vartheta$, with $\beta$ a parameter,
$$
 \begin{split}
       F K(s,e,j,\vartheta)&=K(s+\Delta,e,j,\vartheta),\\
       K_s-s&=O(\varepsilon),\qquad
       K_{e,j,\vartheta}-(e,j,\vartheta)=O(\varepsilon^2).             \tag{2}
 \end{split}
$$
The estimates include derivatives on a smaller rectangle. The chart commutes with translation of $\vartheta$ and is real on real data.

### Construction of the chart

For a compactly supported vector function $g\in H^1(\mathbb R)$ in a real variable $y$, use Fourier inversion in the convention $g(y)=\int\widehat g(t)e^{ity}\,dt$. On $0\le\operatorname{Re} z\le\Delta$ define
$$
     W(z)=\int_{\mathbb R}\widehat g(t)
                         \frac{e^{tz}-1}{e^{t\Delta}-1}\,dt .
$$
The removable quotient at zero uses $z/\Delta$. Then $W(\Delta+iy)-W(iy)=g(y)$. On bounded vertical ranges $W$ is continuous up to the two sides, holomorphic inside, and satisfies
$$
          \sup |W|+\|W(i\,\cdot)\|_{H^1([-B,B])}
                            \le C_B\Delta^{-1}\|g\|_{H^1(\mathbb R)}
                         \qquad(0<\Delta\le1).                         \tag{3}
$$
In fact $\widehat g$ is integrable by Cauchy–Schwarz. For $|t|\Delta\le1$ the quotient is bounded by $C_B/\Delta$ by integrating the numerator derivative along the segment from zero to $z$. For the remaining frequencies the quotient is bounded by an absolute constant. The boundary derivative uses the multiplier $it/(e^{t\Delta}-1)$ bounded by $C(|t|+1/\Delta)$, so Plancherel gives (3). These arguments also justify the formula by smooth approximation.

Choose a real even smooth cutoff $\chi(y)$ equal to one up to height $y_*+3\eta/4$ and supported strictly inside the chart's vertical range, say $(-B,B)$ with $B=y_*+\eta$. Solve
$$
       g(y)=\chi(y)D\big((iy,e,j,\vartheta)+W(iy)\big),
$$
where $D$ ignores the final coordinate. The right side is defined on $[-B,B]$ and extended by zero. This is a contraction on a ball $\|g\|_{H^1}\le C\varepsilon^2$ for a sufficiently large constant $C$. Indeed, on that ball (3) bounds the boundary correction by $O(\varepsilon)$ in $H^1$ and hence in supremum norm. The output has norm $O(\varepsilon^2)$ from (1), and the Lipschitz bound is $O(\varepsilon^2/\Delta)$ by the product rule, the first two derivative bounds on $D$, and the $H^1$ embedding into continuous functions on the fixed interval. The three smaller components of the output have norm $O(\varepsilon^3)$. Uniform iteration gives holomorphic parameter dependence. For real parameters uniqueness under conjugation and $y\mapsto-y$ gives the reality assertion. The construction respects translation of the angle.

On the first strip set $K(z,e,j,\vartheta)=(z,e,j,\vartheta)+W(z)$. Its boundary values obey (2) wherever $\chi=1$. Extend to each adjacent strip using $F$ and $F^{-1}$. The inverse exists on smaller charts by (1). Continuity across the common sides and Morera's theorem give holomorphy, also jointly with the parameters by the same local bounds. To cover a fixed small horizontal width requires $O(1/\Delta)$ extensions. Summing (1) and the identical orders for the inverse keeps the deviations in (2) and prevents exit if the width is chosen inside the original neighbourhood. Cauchy estimates give the derivative bounds. Thus $K$ has an inverse near the segment by its uniform closeness to the identity in first derivatives, with the same component orders for the corrections. This proves (2).

## 2. The periodic defect and the three regular equations

From $K(s,e,j,0)$ follow the true solution for $m$ steps, subtract $\pi$ from the lift of $\alpha$ at the endpoint, and use the inverse chart $K^{-1}$. Denote the resulting coordinates by $(s',e',j',\vartheta')$ and define the unscaled error
$$
                 D_m=(s'-s,e'-e,j'-j,\vartheta') .
$$
We use the component names $d_s,d_e,d_j,d_\vartheta$. The subtraction in $\alpha$ is just the overall sign identification, with no change of $e,j,\vartheta$. All formulas use the branch with $\vartheta'$ near zero. The angle origin is immaterial by rotation equivariance.

For any $0<y<y_*$ this map is defined for $|\operatorname{Im}s|\le y$, small $|\operatorname{Re}s|$, and fixed complex neighbourhoods of $(e,j,\beta)=(E_*,J_*,0)$, shrinking them with $y$ if necessary. This follows from regular averaging and the inverse strip in [ComplexStrip.md](ComplexStrip.md). It is exactly $\Delta$ periodic in $s$ wherever the neighbouring inputs and outputs stay in the chart. Indeed one extra application of $F$ commutes with the $m$ steps and with the $\alpha$ identification, and acts as a translation on both initial and final charts by (2). This defines a periodic function on the whole strip. We will later enlarge this strip for a particular real parameter triple.

Write $p=(e,j,\beta)$ and set
$$
             B_m=(d_s,\varepsilon^{-2}d_e,\varepsilon^{-2}d_\vartheta),
             \qquad C_m=\varepsilon^{-2}d_j .
$$
The bars $\overline B_m,\overline C_m$ will denote their zeroth Fourier modes in $s$, and tildes their differences from these modes. On the fixed strip just described the scaled quantities are bounded uniformly. This uses the integrated derivative (4) of [MirrorDefect.md](MirrorDefect.md) and the smaller component estimates of (2). In particular on a fixed smaller parameter domain, for every $y<y_*$ with suitable domain size,
$$
        |\widetilde B_m|+|\widetilde C_m|\le C_y e^{-2\pi m y}          \tag{4}
$$
on the real $s$ axis, also for any fixed number of parameter derivatives, by Fourier contour translation and Cauchy's formula. In (4) one can use a slightly wider strip first. The bars and all such derivatives are bounded.

We need the following more precise information at the central parameters. Uniformly in the same neighbourhoods
$$
                  d_s=1-\pi/\Omega(e)+O(\varepsilon).
$$
On the slice $e=E_*$, the other three scaled errors equal, up to $O(\varepsilon)$ and with derivatives in $j,\beta$, the expressions
$$
   -\frac{2\pi j}{3\omega}\beta,\qquad
   -\frac{\pi c E_*}{6\omega}\beta,\qquad
   \frac{\pi}{4\omega\sqrt c\,B^4t^2}\,
          \mathscr Q\left(\frac{c(1-t^2)^2}{4t^2}\right)               \tag{5}
$$
in the order $e,j,\vartheta$. Here $B,t$ are obtained from $E_*,j$ as in [MirrorDefect.md](MirrorDefect.md). These are (9) there with $n=1,\lambda=0$. To check that the chart does not affect these limits, the three action and angle corrections of $K$ have derivatives $O(\varepsilon^2)$, and on this slice the returned coordinates after subtracting $\pi$ differ from their starting values by $O(\varepsilon)$ or less. The chart contributions to the three differences are therefore $O(\varepsilon^3)$. The regular averaging error for the integrals divided by $\varepsilon^2$ is $O(\varepsilon)$ as proved there.

It follows that there is a real triple
$$
           p_m=(e_m,j_m,\beta_m)=(E_*,J_*,0)+O(\varepsilon),\qquad
                              \overline B_m(p_m)=0 .                  \tag{6}
$$
Indeed at the limiting triple the derivatives in the first row tend to $(-\pi/(2\omega),0,0)$. The remaining two rows in the columns $j,\beta$ form a uniformly invertible matrix by (5), since the last expression has a simple zero in $j$. Their $e$ derivatives need only be bounded. The inverse matrices at the limiting triple are thus uniformly bounded, the values there are $O(\varepsilon)$, and the second derivatives are uniformly bounded. The elementary contraction proof of the implicit function theorem gives (6), with uniqueness in a fixed neighbourhood.

For every real $s$ solve $B_m(s,p)=0$ in the same way. There is a unique nearby solution $p=p(s)$, $\Delta$ periodic and analytic, with $p(s)-p_m=O(e^{-2\pi m y})$ for any fixed $0<y<y_*$. This estimate holds also on $|\operatorname{Im}s|\le 1/m$, using a slightly wider fixed strip in (4). The remaining scalar equation is $R_m(s)=0$, where
$$
 \begin{split}
   R_m(s)&=C_m(s,p(s))\\
     &=\overline C_m(p_m)+\widetilde C_m(s,p_m)
               -L_m \widetilde B_m(s,p_m)+O(e^{-4\pi m y}),\\
   L_m&=D_p\overline C_m(p_m)(D_p\overline B_m(p_m))^{-1}.             \tag{7}
 \end{split}
$$
This follows from Taylor expansion, including (4) for the parameter derivatives. The error estimate holds on the same shrinking strip. In particular it can be differentiated twice in the rescaled real variable $m s$ without changing its order. The row $L_m$ is bounded, and **its last entry tends to zero**. In fact solving the derivative equations of $\overline B_m$ with right side $(0,0,1)$ gives $o(1)$ in the $e,\beta$ components by (5) and boundedness of the inverse. The $j$ derivative of $\overline C_m$ tends to zero by its expression in (5) at $\beta=0$.

Every candidate non-short shape has a representative satisfying this scalar equation. By selection and the period law, in the present scaling it has $e\to E_*, j\to J_*$ and $\beta\to0$ by [ExponentialPitch.md](ExponentialPitch.md). Choose a phase section with $\alpha$ near zero modulo $\pi$, possible by convergence to the averaged orbit and the vanishing mesh of sections. Use $K^{-1}$ and choose the initial angle zero in this chart. Then the exact return has $D_m=0$. The representative can be taken with $s$ in one period by (2), since all intermediate shifts between its initial $s$ and a period about zero remain inside the local rectangle. Two solutions with the same $s$ modulo $\Delta$ give the same shape by this same translation and uniqueness of $p(s)$. Therefore an upper bound for the number of distinct real roots modulo $\Delta$ suffices.

## 3. A clock regular at the complex critical point

We keep the real parameters $p=p_m$ from (6) fixed until Section 6. Use the uncorrected oscillator with these **numerical values** of $e_m,j_m$ as its invariant values, with initial angle zero and initial mean phase $\Omega(e_m)s$. Write $t_m$ for its axis ratio. Its upper critical time in the $s+h$ plane is
$$
      s_c=\frac{\pi/2+i\rho(t_m)}{\Omega(e_m)},\qquad
      \rho(t)=\operatorname{atanh}t-\frac{t}{1+t^2},\qquad
      y_m=\operatorname{Im}s_c=y_*+O(\varepsilon).
$$
Its real part is $1/2+O(\varepsilon)$. The only approach to the upper singularity on $0\le h\le1$ with $\operatorname{Re}s$ near zero is near $h=1/2$.

Write $P_+=\Pi$, $P_-=\Pi^-$, $Y_+=Y$, $Y_-=Y^-$ for the four independent complexified coordinates. To keep formulas short, in this section put $p=P_+$, $r=P_-$ and $Y=Y_+$, using $p$ here only for the component. The critical orbit point has $p=0$ and $r,Y\ne0$. Use the unrotated averaged field in time $\sigma$,
$$
              (Y_+,Y_-)'=\gamma(p,r),\qquad
                     (p,r)'=-(Y_+,Y_-)/3 .                           \tag{8}
$$
This field is transverse to $p=0$. Thus every nearby complex state has a unique small displacement in the averaged flow to that section. Denote the values of $Y_+,Y_-,r$ on the section by the triple $I_0$ of local invariants. In the neighbourhood, $(p,I_0)$ are regular coordinates. Let $T$ be the integral of $w=pr$ in $\sigma$ along (8) **from the section to the state**. It is a holomorphic function there. Since $p'=-Y/3$,
$$
       T=-\frac{3r}{2Y}p^2+O(p^3),\qquad
       |T|\asymp |p|^2.                                               \tag{9}
$$
On the reference averaged trajectory $T=s+h-s_c$. This follows from the definition of the critical point and $d h=w\,d\sigma$ on the averaged flow, by analytic continuation from the branch below the upper critical point.

Write $\mathcal D_b$ for the $\sigma$ derivative with $(w/\varepsilon)\partial_\phi$ removed, so $\mathcal D_b=F_b\cdot\nabla+(UL_b/2)\partial_\phi$, and write $L_b$ for $L$ in (3) of [MirrorDefect.md](MirrorDefect.md). The following estimates are local on fixed small neighbourhoods of the critical state and its limiting section values. They are uniform for real $\phi$ and bounded $\beta$ in $b=\varepsilon^2\beta$. In these estimates $G=U(v-iu)/2$ and $f=(3v/2+iu)(v-iu)$ as in [InnerObstruction.md](InnerObstruction.md). We claim that there exist periodic corrections
$$
      T^\sharp=T+\varepsilon T_1+\varepsilon^2T_2,\qquad
      I^\sharp=I_0+\varepsilon I_1
$$
such that
$$
 \begin{aligned}
      T_1&=-G/4+O(p),& T_2,\ I_1&=O(|p|^{-2}),\\
      \left|\frac{dT^\sharp}{dh}-1\right|&\le C\varepsilon^2/|T|^2,
           &\left|\frac{dI^\sharp}{dh}\right|&\le C\varepsilon/|T|^2      \tag{10}
 \end{aligned}
$$
where $|T|\ge K\varepsilon$ and $K$ is a sufficiently large fixed constant. All fields on the trajectories here are those of the **actual** equation.

To prove this, use zero-mean phase primitives with
$$
  w\partial_\phi T_1=w-\mathcal D_0T,\qquad
  w\partial_\phi T_2=UL_0/2-\mathcal D_0T_1,\qquad
  w\partial_\phi I_1=-\mathcal D_0 I_0.                               \tag{11}
$$
In the middle equation $L_0$ means $L_b$ at $b=0$. The first and third means vanish by (8). In the second, $T_1$ is odd under $\phi\mapsto P/2-\phi$, $\mathcal D_0$ commutes with that pullback, and $UL_0$ is odd, giving zero mean. Near $p=0$, put $C_0=-Y/2$ and $h_1=v-iu$. The leading field at $b=0$ has
$$
    \mathcal D_0p=C_0(v/2+iu)h_1+O(p),\qquad
    \mathcal D_0r=(C_0r/p)(v/2-iu)h_1+O(1),\qquad
    \mathcal D_0Y_+=O(p),\qquad \mathcal D_0Y_-=O(1).
$$
Differentiating the analytic expansion in (9) therefore gives the contributions $(3/2)(v/2+iu)h_1$ from the derivative in $p$ and $(3/4)(v/2-iu)h_1$ from the derivative in $r$, up to $O(p)$ after division by $w$. Thus
$$
                 \mathcal D_0T/w=3 f/4+O(p)=1+G'/4+O(p)
$$
with prime now the phase derivative. This proves the first bound in (10). The equations for $T_2,I_1$ give poles of order at most two, since a differentiation by $\mathcal D_b$ raises the pole order by at most one and $w$ has a simple zero. These pole estimates include phase derivatives by the explicit smooth coefficients. The difference $\mathcal D_b-\mathcal D_0$ has the same bounds with a factor $O(\varepsilon^2)$. Substitution of (11) in the $\sigma$ derivatives leaves errors bounded by $C\varepsilon^2|p|^{-3}$ for $T^\sharp-h$ and $C\varepsilon|p|^{-3}$ for $I^\sharp$. Here $h_\sigma=w+\varepsilon U L_b/2$, with $|UL_b|\le C/|p|$, so $|h_\sigma|\ge c_1|p|$ for the stated cutoff. This proves (10).

## 4. A contour at distance of order $\varepsilon$

We give the continuation estimates, including control through the narrow part of the contour. Choose a small fixed $\chi>0$ so that the reference motion for $1/2-\chi\le h\le1/2+\chi$ lies inside the local neighbourhood of (9) when $s$ is near the limiting upper critical starting time $i y_*$. At the critical point the motion is understood on the branch approached from below. Use $h_a=1/2-\chi,\ h_b=1/2+\chi$. For $h\le h_a$ the reference motion extends regularly to a complex neighbourhood of this starting time, and for $h\ge h_b$ the outgoing reference motion also extends regularly there from below. This follows from the explicit inverse angle. At height $\rho(t)$ all points except the critical one are regular on the inverse branch in question. Indeed in the strip argument of [ComplexStrip.md](ComplexStrip.md) equality in the boundary height estimate is possible only at $\operatorname{Re}\xi=\pi/2\bmod\pi$. The angle and the corresponding $w$ are regular at the two fixed cut locations.

Let $I_{*,m}$ be the reference section values at $s+h=s_c$; they are independent of the initial time shift $s$. The reference position is determined by $E=e_m,J=j_m,\theta=0$. By regular averaging on the incoming interval and (2) we have at $h_a$
$$
 \begin{split}
     T^\sharp(h_a)&=s+h_a-s_c+\varepsilon d_m(s),\\
     I^\sharp(h_a)&=I_{*,m}+O(\varepsilon).
 \end{split}                                                         \tag{12}
$$
Here $d_m$ and its first derivative are uniformly bounded on a fixed complex neighbourhood of $i y_*$. Indeed the first difference defining $\varepsilon d_m$ is holomorphic and $O(\varepsilon)$ on a slightly larger neighbourhood by the ordinary bounded-interval averaging estimate and (10) at fixed distance from the singularity. The continuation of $T=s+h_a-s_c$ at this location is the one in (9). Importantly, (12) uses neither the matched return nor the value of any Fourier coefficient.

Write $H_0$ for a large positive **constant** and take an integer $k$ nearest to $m\operatorname{Re}s_c$. Define
$$
    d_m^0=d_m(s_c-k\Delta),\qquad
    s_0=s_c-k\Delta-\varepsilon(d_m^0+iH_0),\qquad
                s=s_0+\varepsilon x,\quad 0\le x\le P .               \tag{13}
$$
This horizontal contour has width exactly $\Delta$. For large $H_0$ it lies below the critical height. For the entire rectangle between the contour and the real axis the defect is holomorphic with matching vertical edges. We verify this now.

Away from a fixed small neighbourhood of the critical height the ordinary regular bounds apply. In the remaining part put
$$
         T_{\rm lin}(h)=s+h-s_c+\varepsilon d_m(s),\qquad
         \delta=y_m-\operatorname{Im}s .
$$
Here $\delta\ge(H_0-C)\varepsilon$. Thus
$$
                 |T_{\rm lin}(h)|\asymp |h-h_c|+\delta,
          \qquad h_c=\operatorname{Re}(s_c-s-\varepsilon d_m(s)).
$$
On the first-exit region where $|T|\ge |T_{\rm lin}|/2$ and the state stays in the local chart, integration of (10) gives
$$
 \begin{aligned}
   |T^\sharp(h)-T_{\rm lin}(h)|&\le C\varepsilon^2/\delta,\\
   |I^\sharp(h)-I_{*,m}|&\le C(\varepsilon+\varepsilon/\delta).
 \end{aligned}                                                       \tag{14}
$$
Indeed $\int_{\mathbb R}(|h-h_c|+\delta)^{-2}\,dh=2/\delta$. Before the midpoint $h_c$ one can use $|h-h_c|+\delta$ in the denominators instead of $\delta$ by integrating only up to $h$. Also $|T-T^\sharp|\le C\varepsilon$ and $|I_0-I^\sharp|\le C\varepsilon/|T|$. Choose the local domains and cuts first. Then fix $H_0$ large enough to ensure $|T_{\rm lin}|/2\ge K\varepsilon$ everywhere here, with $K$ as in (10), and to improve the other bootstrap bounds. Finally take $\varepsilon$ small. More explicitly, $|T-T_{\rm lin}|\le C\varepsilon$ and $\operatorname{Im}T<0$ across the passage. The invariants stay in a fixed small neighbourhood of $I_{*,m}$ and $p$ stays small by (9) if the fixed cut locations and the neighbourhood of the critical height were chosen sufficiently small. One may choose the chart first as a product in $(p,I_0)$ and use smaller concentric sets for the reference. This prevents exit through either component and proves (14). The square root in the inverse of (9) is the continuous branch in the lower half of the $T$ plane, with the sign chosen at $h_a$. Indeed $T=p^2$ times an analytic unit which has an analytic square root in this local chart.

At $h_b$, which is a fixed distance from the critical location, the state therefore differs from the reference on the outgoing branch by $O(1/H_0)+O(\varepsilon)$. The constants may depend on the fixed cuts. Regular averaging on the rest of the interval keeps the endpoint within the inverse chart of (2) after identifying $\alpha$ modulo $\pi$. The original variables suffice during the passage. The final lift can be chosen in the regular endpoint chart by continuation from below, since the errors there stay small. Thus the defect remains holomorphic and bounded in **unscaled** coordinates. These arguments apply also in a neighbourhood of the rectangle and with the initial real part shifted by one step, by increasing the bound on the allowed $O(\varepsilon)$ real width. The chart relation (2) proves periodic matching of the edges.

On the top edge (13) specifically,
$$
                 T_{\rm lin}(h)=h-k\Delta+\varepsilon(x-iH_0)
                                                   +O(\varepsilon^2), \tag{15}
$$
by the derivative bound in (12). The constant in this last error bound may depend on the fixed $H_0$. In particular the imaginary part of this reference has an order-$\varepsilon$ displacement with a **fixed** coefficient. We shall let $m\to\infty$ with $H_0$ fixed, chosen as large as needed.

## 5. Matching to the inner scattering map

In the layer put
$$
             v_0=\frac{h-k\Delta}{\varepsilon},\qquad
             P_+=\sqrt\varepsilon\, p,\qquad P_-=r ,
$$
so $p$ now denotes the scaled component. The fast oscillator argument is $kP+v_0$, equivalent to $v_0$. For bounded $v_0$, (9), (14), and (15) keep $|p|$ bounded above and bounded away from zero, while $r,Y_+$ stay bounded away from zero. More generally on every fixed finite range of $v_0$ as $m\to\infty$ we have $|p|^2\asymp H_0+|v_0|$, with constants independent of that range. In the scaled equations the denominator is
$$
                 pr+\sqrt\varepsilon\, U L_b/2,
$$
of size comparable to $|p|$ by the large cutoff. Thus the rescaled fields and their derivatives on each compact range are bounded. For any subsequence of top-edge points with $x\to x_*$ there are further subsequences converging on compact $v_0$ intervals to a solution of (1) in [InnerObstruction.md](InnerObstruction.md) written in the independent variable $v_0=\phi\bmod P$ with a continuous lift. This follows by the substitution there, followed by division by the nonzero phase speed.

Let $(Y_*,Y^-_*,r_*)=\lim I_{*,m}$, with $r_*,Y_*\ne0$, and put $C_0=-Y_*/2$. The limiting $Y_+,Y_-$ are constant. Before the midpoint the strengthened (14) and the bound on $I_0-I^\sharp$ give
$$
               I_0-I_{*,m}=O(\varepsilon)+O(1/(H_0+|v_0|))
$$
for negative $v_0$ sufficiently far to the left. On taking first the compact limit and then $v_0\to-\infty$, the section values in that limit are $(Y_*,Y^-_*,r_*)$, since the unscaled $P_+$ tends to zero at every fixed $v_0$. This identifies the two constant positions and the incoming amplitude.

For the longitudinal variable use
$$
             z=\frac{3p^2 r}{4C_0},\qquad q(v_0)=v_0+G(v_0)/4 .
$$
Indeed (9) gives $T/\varepsilon\to z$ on compact inner intervals, and $T_1\to-G/4$. Before the midpoint the strengthened (14) gives
$$
     \frac{T^\sharp-T_{\rm lin}}{\varepsilon}=O(1/(H_0+|v_0|)),
        \qquad \varepsilon T_2=O(1/(H_0+|v_0|)).
$$
Together with (15) these estimates give the incoming asymptote
$$
                   q(v_0)-z(v_0)\ \longrightarrow\ -x_*+iH_0
                                  \quad(v_0\to-\infty).                \tag{16}
$$
The second correction in (11) was used to keep this a finite limit with the prescribed additive constant.

### The inner phase contour

The scalar equation is (1) of [InnerScattering.md](InnerScattering.md), with $q$ on the image of the real $v_0$ axis. We explain why the scattering result there for real $q$ is identical on this contour. Let $\Phi(q)$ denote the local inverse of $v\mapsto v+G(v)/4$ from Section 2 of [InnerObstruction.md](InnerObstruction.md), on the entire real $q$ line. For real $v$ join $q=v$ to $q=v+G(v)/4$ by the image of the segment from $\Phi(v)$ to $v$ in the oscillator strip. This is a smooth periodic family of paths up to translation by $P$, of bounded length and inside a compact substrip modulo $P$ before applying the image map. Both the function $H(q)$ of the scalar equation and its derivative are bounded there.

Continue the real-contour solution with incoming phase $I=-x_*+iH_0$ along these short paths by $dz/dq=(1-H(q)/z)^{-1}$. The solution constructed in [InnerScattering.md](InnerScattering.md) has $|z|\ge c(H_0+|v|)$ for $q=v$ on the real line. This remains true along the paths for large $H_0$, because the right side is bounded by two while the paths have bounded length. The resulting function at the other ends solves the same equation along the image curve. For instance, writing $q(v,t)$ for the paths and $f(q,z)=(1-H(q)/z)^{-1}$, the difference $z_v-fq_v$ obeys a homogeneous linear equation in $t$ with zero initial value, by differentiating $z_t=f q_t$. Moreover the change of $q-z$ on each path is $O(1/(H_0+|v|))$, preserving both asymptotes. The incoming limit uniquely determines the solution on this curve because differences of two such solutions near $-\infty$ obey a linear equation with coefficient $O(|v|^{-2})$, integrable there. The same continuation preserves the outgoing amplitude ratio. Explicitly, the derivative $\partial_I z$ on each short path changes by a factor $1+O((H_0+|v|)^{-2})$ by the variational equation. The constant multiplier $r(1-H/z)\partial_I z$ in Section 4 of [InnerScattering.md](InnerScattering.md) therefore gives
$$
             r(+\infty)=r_*\,/\,F_{\rm sc}'(-x_*+iH_0),               \tag{17}
$$
where $F_{\rm sc}$ is the scattering map in that paper. This proves (17) for any subsequential inner limit above. There is no change of fast phase by a nonintegral number of fast periods in (16), since the origin used $k\Delta$.

### Exiting the layer

To connect (17) back to the endpoint, fix $V>0$ large. Integrating the second estimate of (10) from $h=k\Delta+\varepsilon V$ to $h_b$ and including the endpoint corrections gives
$$
          |I_0(h_b)-I_0(k\Delta+\varepsilon V)|
                             \le C/(H_0+V)+O(\varepsilon).             \tag{18}
$$
The estimate uses (14)–(15) on the outgoing side. At the inner endpoint of (18), for fixed $V$ the unscaled $P_+$ tends to zero. Therefore the section values there tend along the subsequence to $(Y_*,Y^-_*,r(V))$. Letting $V$ tend to infinity in (18) determines the limiting section data at $h_b$ as the same two positions and the amplitude (17).

The uncorrected $E,J$ are conserved along (8), hence can be calculated from the section values at $P_+=0$. Using $J=(Y_-P_+-Y_+P_-)/(2i)$, their values there are
$$
              E=Y_+Y_-/c,\qquad J=-Y_+r/(2i).
$$
In particular $E$ is unchanged by the passage and $J$ is multiplied by $1/F_{\rm sc}'$. Ordinary averaging from $h_b$ to the endpoint preserves these limits. The local chart and corrected coordinates used in $D_m$ differ from the uncorrected ones by quantities tending uniformly to zero in the regular endpoint regions. We have proved on (13), uniformly for $0\le x\le P$,
$$
 \begin{split}
       d_e(s,p_m)&=o(1),\\
       d_j(s,p_m)&=J_* \big(1/F_{\rm sc}'(-x+iH_0)-1\big)+o(1),\\
       d_s(s,p_m),\ d_\vartheta(s,p_m)&=O(1).                          \tag{19}
 \end{split}
$$
Uniformity follows by the preceding proof along every convergent subsequence of $x$ and continuity of the limiting functions. The error $o(1)$ is in $m$ with $H_0$ fixed.

## 6. Extraction of the first coefficient and conclusion

Use the Fourier convention $f(s)=\sum_l \widehat f(l)e^{2\pi i m l s}$. Integration of the negative first coefficient on (13) gives
$$
         \widehat f(-1)=e^{2\pi i m s_0}
                 \frac1P\int_0^P f(s_0+\varepsilon x)e^{i\kappa x}\,dx .
$$
This is justified for each unscaled error by Section 4. The prefactor has modulus
$$
                  e^{-2\pi m y_m}\exp(\kappa(H_0+\operatorname{Im}d_m^0)),
$$
where $d_m^0$ stays bounded. By (3) of [InnerScattering.md](InnerScattering.md) the function $1/F_{\rm sc}'(I)-1$ is analytic in $e^{i\kappa I}$ at zero and has linear coefficient $-2\pi\kappa A_{\rm in}$ with $|A_{\rm in}|>3/50$. Its integral in (19) against $e^{i\kappa x}$ extracts exactly that coefficient multiplied by $e^{-\kappa H_0}$. Thus with $\mu_m=e^{-2\pi m y_m}$ we have
$$
 \begin{aligned}
     |\widehat d_j(-1)|&\asymp\mu_m,\qquad
     |\widehat d_e(-1)|=o(\mu_m),\\
     |\widehat d_s(-1)|+|\widehat d_\vartheta(-1)|&=O(\mu_m).
 \end{aligned}                                                       \tag{20}
$$
All coefficients here are at $p=p_m$. The lower bound uses $J_*>0$. In particular the small fixed factor $e^{-\kappa H_0}$ in the integral is harmless because $H_0$ was fixed **before** taking $m$ large.

We now return to the scalar equation (7). Choose $y_*/2<y<y_*$. Its direct term $\widetilde C_m$ has negative first coefficient of magnitude comparable to $\varepsilon^{-2}\mu_m$. In $L_m\widetilde B_m$ the part from the time coordinate costs $O(\mu_m)$, the part from $e$ costs $o(\varepsilon^{-2}\mu_m)$, and the part from $\vartheta$ costs $o(\varepsilon^{-2}\mu_m)$ since the last entry of $L_m$ tends to zero. The remainder of (7) is also $o(\varepsilon^{-2}\mu_m)$. Hence
$$
                        |\widehat R_m(-1)|\asymp\varepsilon^{-2}\mu_m .
$$
The terms of order $|l|\ge2$ of the linear part in (7) are $O(e^{-4\pi m y})$ in $C^2$ in the variable $m s$, by (4) and the fixed wider strip used there. The remainder is bounded in the same norm as noted after (7). Thus, after removal of a constant and division by its first harmonic amplitude, $R_m$ is a cosine with some phase plus an error tending to zero in $C^2$ of one period. It is real on the real line. Its derivative has exactly two zeros per period for large $m$, since it has fixed sign away from neighbourhoods of the two extrema of the cosine and is strictly monotone inside each of those neighbourhoods. Rolle's theorem on the circle allows at most two distinct zeros of $R_m$.

The two known noncircular elliptic-limit mirror profiles provide two distinct shapes. The representative argument at the end of Section 2 now excludes all other elliptic-limit shapes in this class, including exponentially small nonzero rotation. Adding the short family gives the theorem.

This extraction used a single passage through $P_+=0$ in the limiting complex trajectory. With more than one half revolution there are several passages and their effects can cancel. The argument does not claim an exclusion of nonsymmetric profiles for those integer pairs or in the small-stress layer.


## Verification of two steps in Lean

The full complex matching and its relation to the geometry are written arguments. The two finite-frequency bounds and the full norm test use [integer arithmetic](verify_inner_modes.py), with error control in [InnerObstruction](InnerObstruction.md). The following deductions have independent Lean proofs.

1. At either first frequency, the estimates following equation (6) of the coefficient proof imply convergence to a coefficient of modulus greater than $3/50$. See [InnerReserve](../../SolitonClassification/InnerReserve.lean) and [InnerLimit](../../SolitonClassification/InnerLimit.lean). The hypotheses are explicit scalar inequalities on the first pair, the complement, and the coefficient after removal of its alternating phase. These deductions are independent of the representation by a Borel transform.
2. In Section 6 put $x=2\pi m s$ and divide the real function by twice the modulus of its first Fourier coefficient. Its first and second derivatives in $x$ approach $-\sin(x+\phi)$ and $-\cos(x+\phi)$ uniformly for a suitable phase. Once both errors are below $1/2$, [TwoExtrema](../../SolitonClassification/TwoExtrema.lean) proves that every level occurs at most twice in any half-open period. The constant term can be arbitrary.

[Audit of the three modules](SinglePassVerification.json)
