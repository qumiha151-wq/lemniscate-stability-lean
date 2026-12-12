# Multiple complex passages and completeness of the three shapes

**Research manuscript with partial Lean verification.** The bounds on turning and stress in the theorem are essential to its scope. A guide to the verified steps appears in Section 6.

We prove the version of [ThreeShapes.md](ThreeShapes.md) **without a mirror hypothesis**, keeping the bounded turning and stress assumptions. The proof uses the first harmonics of two different inner scattering integrals. The larger effect alone would give an incorrect phase equation at the next passage. The extra term in [EnergyScattering.md](EnergyScattering.md) determines the leading interaction between successive passages.

**Theorem.** Fix $N\ge1$ and $0<\delta<t_*^2$. Consider primitive profiles of turning number $N$ in the normalization $a^2+b^2=1$, $a>0$. Write $A^2=\max|S|$. For $A$ sufficiently large and $\min |S|\ge\delta A^2$ every such profile has a mirror symmetry and $b=0$. In particular, for each sufficiently large integer $M$ coprime to $N$ there are exactly three shapes with $2M$ inflections in this range. These are the circular-limit and two elliptic-limit shapes of [ThreeShapes.md](ThreeShapes.md). The same assertions apply with the stress bound replaced by $\min|S|>K A^{2/3}$ for sufficiently large fixed $K=K(N)$, by [StressGap.md](StressGap.md). The threshold in $A$ can depend on the fixed data.

This is a bounded-turning, high-stress assertion away from the small-stress layer. There is no classification of arbitrary similarity profiles claimed here. In addition to the analytic estimates the proof uses the two integer certificates linked from [InnerObstruction.md](InnerObstruction.md) and [EnergyScattering.md](EnergyScattering.md).

## 1. One approximate half turn

Use the results of Sections 1–2 of [ThreeShapes.md](ThreeShapes.md) and selection in [SelectedEccentricity.md](SelectedEccentricity.md). It suffices to count the non-short profiles at fixed $n$ and large $m$ with $\gcd(n,m)=1$, where the least support period advances the frame through $n\pi$ and the fast oscillator through $mP$. The relation to $N,M$ is as in [MirrorDefect.md](MirrorDefect.md). The short family is already classified. The case $n=1$ was proved in [SinglePass.md](SinglePass.md). In this proof $n\ge2$ is fixed.

Put
$$
 \varepsilon=1/(mP),\quad \ell=\sqrt\varepsilon,\quad
 \Delta=1/m=P\varepsilon,\quad \kappa=2\pi/P,\quad b=\varepsilon^2\beta .
$$
We use the normalizing radius $\sqrt{mP}$ in the oscillator formulas of [MirrorDefect.md](MirrorDefect.md). Keep the local chart $K$ of Section 1 of [SinglePass.md](SinglePass.md), with the following changes to the reference size and vertical range,
$$
 \Omega(e)=2\omega/e,\qquad
 p(e)=\pi/\Omega(e),\qquad
 E_*=\frac{2\omega}{n\pi},\quad J_*=\frac{\sqrt c\,E_*t_*}{1+t_*^2},
      \qquad y_*=\frac{\rho_*}{n\pi}.
$$
Thus $p(E_*)=1/n$. We reserve $p$ for this linear half-period function. Denote the parameter triple $(e,j,\beta)$ by $b_0$ when no index is needed, and its central value by $b_*=(E_*,J_*,0)$. The angle coordinate $\vartheta$ is cyclic. All lifts and complexifications are as in that proof. The chart conjugates a single fast step $F$ to translation of $s$ by $\Delta$ near $\operatorname{Re}s=0$, on a rectangle of fixed positive width and height extending a little past $\pm y_*$. Its estimates are unchanged since the chart construction is local at a regular vertical segment.

Choose $k$ nearest to $m/n$ and put
$$
              \tau=k\Delta,\qquad a_0=\tau-1/n .
$$
Starting from $K(s,e,j,\vartheta)$ take $k$ fast steps, subtract $\pi$ from the resulting lift of $\alpha$, and apply $K^{-1}$. Write the coordinate changes as
$$
                 d=(d_s,d_e,d_j,d_\vartheta)=d(s,b_0).
$$
These changes are independent of $\vartheta$ and have period $\Delta$ in $s$ by (2) of [SinglePass.md](SinglePass.md). We use bars for their means in $s$. The estimates of Section 2 there apply for this interval, now of length $\tau=1/n+O(\varepsilon)$ in the clock $h=\varepsilon\phi$. More explicitly, on every fixed strip $|\operatorname{Im}s|\le y<y_*$ and sufficiently small fixed complex neighbourhood of $b_*$,
$$
 d_s=\tau-p(e)+O(\varepsilon),\qquad
                d_e,d_j,d_\vartheta=O(\varepsilon^2).                 \tag{1}
$$
The same bounds apply to parameter derivatives of the errors on smaller neighbourhoods. At $e=E_*$ the scaled changes $\varepsilon^{-2}(d_e,d_j,d_\vartheta)$ are, up to $O(\varepsilon)$ including $j,\beta$ derivatives,
$$
   -\frac{2\pi j}{3\omega}\beta,\qquad
   -\frac{\pi c E_*}{6\omega}\beta,\qquad
   \frac{\pi}{4\omega\sqrt c\,B^4t^2}\,
          \mathscr Q\left(\frac{c(1-t^2)^2}{4t^2}\right),              \tag{2}
$$
where $B,t$ are determined by $E_*,j$. Indeed the reference motion is one half turn plus time $O(\varepsilon)$, so the same integral averages hold. The chart changes contribute $O(\varepsilon^3)$ to the unscaled differences on that slice because the endpoint returns within $O(\varepsilon)$ after angle identification.

Set
$$
 M=\left(\overline d_s-a_0,\ \varepsilon^{-2}\overline d_e,\
                   \varepsilon^{-2}\overline d_\vartheta\right),\qquad
                   C=\varepsilon^{-2}\overline d_j.
$$
By (1)–(2) there is a real triple $b_m=(e_m,j_m,\beta_m)=b_*+O(\varepsilon)$ for which $M(b_m)=0$. Its derivative matrix $D M(b_m)$ is uniformly invertible. Moreover the row
$$
        L_m=D C(b_m)\,(D M(b_m))^{-1}
             \quad\text{is bounded and}\quad (L_m)_3=o(1).             \tag{3}
$$
This is the same matrix argument as Section 2 of [SinglePass.md](SinglePass.md). The first row fixes $e$ with limiting derivative $-p'$, where $p'=\pi/(2\omega)>0$. On the fixed-size slice the second row fixes $\beta$ and the third fixes $j$ since the zero at $t_*$ is simple. In the $j,\beta$ columns the derivative of $C$ tends to a row with zero $j$ entry. The remaining $e$ derivatives need only be bounded. Uniform second derivative bounds follow on a fixed neighbourhood by (1). These facts prove the claims by the local inverse estimate and also imply uniform uniqueness near $b_*$.

## 2. One-sided coefficients of the short return

We use the critical time as a function of the two invariant values. For this formula use the uncorrected averaged orbit with those numerical invariant values. Put
$$
  S(e,j)=\frac{\pi/2+i\rho(t)}{\Omega(e)},\qquad
  \rho(t)=\operatorname{atanh}t-\frac{t}{1+t^2},\qquad
  S_m=S(e_m,j_m),\qquad y_m=\operatorname{Im} S_m,\qquad
  \mu=\exp(-\kappa y_m/\varepsilon).
$$
Here $y_m=y_*+O(\varepsilon)$, and $S$ extends holomorphically near $E_*,J_*$. Define
$$
 X(s,e,j)=\mu\exp\!\left[-\frac{i\kappa}{\varepsilon}
                                 (s-S(e,j)+S_m)\right].
$$
For complex arguments write $X^+(s,e,j)=\overline{X(\bar s,\bar e,\bar j)}$ and use the same convention on coefficients. We require a one-sided Fourier expansion on a **fixed** parameter neighbourhood,
$$
             d(s,b_0)=\bar d(b_0)+D^-(X,b_0)+D^+(X^+,b_0),
       \qquad D^-(X,b_0)=\sum_{h\ge1}D_h(b_0) X^h .                    \tag{4}
$$
Here $D^+(Y,b_0)$ uses the conjugate coefficient functions and powers of $Y$. We use independent variables for the two series when indicated. The use of $S(e,j)$ in the exponent is essential.

We prove the following estimates. Both series converge and are uniformly bounded on a fixed small disk, holomorphically in $b_0$ on a fixed complex neighbourhood of $b_*$. The component $D^-_e$ is $O(\ell)$ there. Write $D_1$ for the coefficient of $X$, and define
$$
              A_m=(D_1)_e(b_m)/\ell,\qquad B_m=(D_1)_j(b_m).
$$
Then
$$
                  |A_m|\asymp 1,\qquad |B_m|\asymp 1 .                \tag{5}
$$
Finally put $d^-=\bar d+D^-$, including the constant part but no positive harmonics. On a possibly smaller fixed disk,
$$
 \begin{split}
 d^-_s={}&\tau-p(e+d^-_e)
            +S(e+d^-_e,j+d^-_j)-S(e,j)
            +\varepsilon U_m(X,b_0),                                 \tag{6}
 \end{split}
$$
where $U_m$ is holomorphic and uniformly bounded, as are its derivatives on smaller disks. In particular (6) includes the change of the next critical time, not just the change of the half period.

### Uniform continuation and the clock

Use Sections 3–5 of [SinglePass.md](SinglePass.md), with the critical height and reference period as above. The two cuts can be chosen at $h_a=1/(2n)-\chi,\ h_b=1/(2n)+\chi$ for small fixed $\chi$. We detail the uniformity needed for (4), since parameter differentiation near an unshifted singularity would lose powers of $1/\varepsilon$.

For complex $b_0$ near $b_*$ use an upper contour of width $\Delta$ in $s$,
$$
        s=S(e,j)-r_0\Delta+\varepsilon(x-iH_0),
                         \qquad 0\le x\le P,                         \tag{7}
$$
where $r_0$ is an integer nearest to $m/(2n)$ and $H_0$ is a sufficiently large fixed constant. The real part of $s$ need only lie in a fixed small horizontal interval, achieved by shrinking the parameter neighbourhood. On this contour the reference clock near its critical point is $T=s+h-S(e,j)$. Its analytic expression in the state is (9) of [SinglePass.md](SinglePass.md), obtained from the unrotated oscillator by integrating $w$ from its complex section $P_+=0$. The reference section triple $I_0$ depends holomorphically on the parameters. The incoming expansion at $h_a$ is
$$
                 T^\sharp(h_a)=s+h_a-S(e,j)+O(\varepsilon)
$$
by regular averaging. The estimates there and (10) of that proof apply uniformly on these complex neighbourhoods. Specifically the reference before $h_a$ and the outgoing reference after $h_b$ stay in regular compact sets for $s$ close to $S(e,j)-1/(2n)$ by analytic continuation from below. The interior estimates involve only a small fixed product neighbourhood of a transverse section with $Y_+,P_-\ne0$, and the oscillator phases are real throughout. These properties persist for small fixed complex perturbations of the initial parameters.

For points vertically between (7) and the real $s$ axis, near the upper edge, put $\delta=\operatorname{Im}(S(e,j)-s)\ge H_0\varepsilon$. The real part of the reference crossing time is $r_0\Delta+O(\varepsilon)$. The argument of (14) in [SinglePass.md](SinglePass.md) applies unchanged, giving
$$
 \begin{split}
      |T|&\asymp |h-r_0\Delta|+\delta,\qquad
      T=s+h-S(e,j)+O(\varepsilon),\\
      I_0(h)-I_0^{\rm ref}&=O(\varepsilon/\delta+\varepsilon)
                                 \quad(h_a\le h\le h_b).             \tag{8}
 \end{split}
$$
For clarity, $\delta$ is used only in a fixed neighbourhood of the critical height. Farther below, (1) applies on shrinking the parameter neighbourhood once. The lower-half-plane branch of the square root of $T$ continues across the near passage as in that proof. The state at $h_b$ is sufficiently close to the outgoing reference to continue regularly to the end. All unscaled differences are bounded on this region. The endpoints have the required local lifts after subtracting $\pi$. Values on adjacent vertical edges agree by period translation, with the same estimates for a slightly larger real width. In particular the Fourier contour can be moved from any real initial period to (7).

At the end compare the actual state with the averaged trajectory started from its state at $h_b$. By regular averaging its endpoint error is $O(\varepsilon)$. For that averaged trajectory the local clock $T$ based at the critical section continues to the endpoint as the mean-phase time minus the critical time. The branch is fixed by the outgoing reference, and stays so under the small perturbations of (8). Thus its value at $h_b$, advanced by $\tau-h_b$, equals
$$
               s+d_s+p(e+d_e)-S(e+d_e,j+d_j)+O(\varepsilon).
$$
Here the chart (2) in [SinglePass.md](SinglePass.md) costs $O(\varepsilon)$, and the endpoint invariants can be used up to that same error since this comparison takes place entirely on the outgoing regular portion. The added period $p$ restores the $\pi$ subtracted in the return. Comparing with (8) proves (6) on (7) for the **full** changes with a bounded remainder. There is no multiplier $1/\varepsilon$ in this comparison of clocks.

### The size and first coefficient of $d_e$

There is a stronger uniform estimate on the same contours. For the uncorrected invariant $E$ take just the first correction $E^\sharp=E+\varepsilon E_1$ from [MirrorDefect.md](MirrorDefect.md). Near $P_+=0$ one has $\mathcal D_0 E=O(1)$ since $E=P_+P_-+Y_+Y_-/c$ and the only state component with a simple pole in its velocity is $P_-$. Thus $E_1=O(1/|P_+|)$ and
$$
           \left|\frac{dE^\sharp}{dh}\right|
                           \le C\varepsilon |T|^{-3/2} .              \tag{9}
$$
Indeed differentiation of the correction raises the pole order by at most one before division by the clock speed of order $|P_+|$. The change of generator of order $\varepsilon^2$ is included in this bound. By (8), the total variation in (9) costs $C\varepsilon/\sqrt\delta$ or less. At the two fixed cuts and throughout the regular outer portions the use of the true $E$ instead of its correction costs $O(\varepsilon)$. This gives $d_e=O(\ell)$ uniformly on (7).

For the first Fourier coefficients set $b_0=b_m$ real and use the slightly adjusted version of (7) from (12)–(15) of [SinglePass.md](SinglePass.md),
$$
        s=S_m-r_0\Delta+\varepsilon(x-iH_0-d_m^0),\qquad 0\le x\le P,  \tag{10}
$$
where $d_m^0$ is the bounded longitudinal correction at $h_a$ evaluated at $s=S_m-r_0\Delta$. All bounds still hold with a larger fixed $H_0$. The incoming inner phase is $I=-x+iH_0$ by the clock expansion there. The inner and outer matching of the $J$ component in (19) of that proof gives
$$
         d_j=J_*(1/F_{\rm sc}'(I)-1)+o(1).
$$
Here $F_{\rm sc}$ is the scattering map of [InnerScattering.md](InnerScattering.md). The change of $E$ has the sharper limit
$$
              d_e/\ell=C_* \mathcal J(I)+o(1),                         \tag{11}
$$
where $\mathcal J$ is (1) of [EnergyScattering.md](EnergyScattering.md), and $C_*$ is a fixed nonzero choice of the square root in Section 1 there.

To verify (11), the contribution of the two regular portions and their endpoint coordinates to $d_e/\ell$ is $O(\varepsilon/\ell)$. Outside $|h-r_0\Delta|\le\varepsilon V$ inside the local portion, (8)–(9) bound the two remaining tails, after division by $\ell$, by $C/\sqrt V$ for $V$ large. This includes the corrections at the inner cuts by $|E_1|\le C/|P_+|$. On the compact inner range the rescaled derivative converges along subsequences to (3) of [EnergyScattering.md](EnergyScattering.md), with the incoming condition and the unique continuation on the real fast phase contour proved in Section 5 of [SinglePass.md](SinglePass.md). The branch of $P_+/\sqrt T$ is fixed at the incoming cut, so the corresponding sign of $C_*$ is independent of $x$. Indeed this quotient is an analytic nonzero factor of the local coordinates with a fixed sign on the incoming branch, and the square root of the inner $z$ stays in the lower-half-plane branch. Taking $V\to\infty$ proves (11), uniformly by the same subsequence argument. In particular the first harmonic does not vanish by (2) of [EnergyScattering.md](EnergyScattering.md).

### Fourier consequences

In the convention that the negative harmonic of index $h$ multiplies $\exp(-i\kappa h s/\varepsilon)$, (4) uses
$$
       D_h(b_0)=\mu^{-h}
                 e^{-i\kappa h(S(e,j)-S_m)/\varepsilon}\widehat d(-h,b_0).
$$
The integral for this coefficient on (7) has the factor
$\exp(\kappa h H_0)$ in modulus, with all the parameter-dependent critical height canceled. Hence $|D_h|\le C e^{\kappa h H_0}$ uniformly in the fixed parameter neighbourhood and the $e$ component has the improved factor $\ell$. Complex conjugation gives the other series. This proves (4) with the stated convergence and bounds. Integrating (10)–(11) against $e^{i\kappa x}$ extracts the first coefficients. For $d_j$ and $d_e/\ell$ the leading coefficients are nonzero constants times $e^{-\kappa H_0}$ by the Taylor series of the two scattering functions in $e^{i\kappa I}$. The contour prefactor has magnitude $\exp(\kappa(H_0+\operatorname{Im} d_m^0))$, with $d_m^0$ bounded. This proves (5).

To justify (6) as a disk estimate, if necessary use a larger fixed $H_0$ in (7) than the one already used in obtaining the coefficient bounds. Then (7) corresponds to a fixed small circle $|X|=e^{-\kappa H_0}$ in the common convergence disk. The omitted positive-frequency series on that circle is exponentially small by (4), since
$$
                X X^+=\mu^2\exp\!\left(\frac{i\kappa}{\varepsilon}
                                      (S-S^+ - S_m+\overline{S_m})\right)
$$
has exponentially small modulus uniformly on the small complex parameter domain. Here $S^+(e,j)=\overline{S(\bar e,\bar j)}$. The one-sided changes $d^-$ are uniformly small on the whole disk by reducing its radius, so $S(e+d^-_e,j+d^-_j)$ is analytic there. Replacing the full changes on the circle by $d^-$ costs an exponentially small error. The maximum principle applied to the discrepancy in (6), followed by Cauchy estimates, proves (6) on a fixed disk. It is this one-sided identity that will be used in the resonance calculation.

## 3. A finite cyclic system and its analytic parameters

Label the $n$ successive states by $i=0,\ldots,n-1$. The angle $\vartheta$ can be integrated last because it does not enter the changes. Write
$$
       s_i=s+i a_0+\sigma_i,\qquad \sum_i\sigma_i=0,\qquad
       c_i=(e_i,j_i,\beta)
$$
with $\sigma_i,e_i,j_i$ periodic lists of length $n$ and a common $\beta$. Use $d(i)=d(s_i,c_i)$ and brackets for averages over the list. We impose
$$
 \begin{aligned}
      \sigma_{i+1}-\sigma_i&=d_s(i)-a_0,\\
      e_{i+1}-e_i&=d_e(i),\\
      j_{i+1}-j_i&=d_j(i)-\Lambda,\qquad \Lambda=\langle d_j\rangle,\\
                \langle d_\vartheta\rangle&=0 .                       \tag{12}
 \end{aligned}
$$
The remaining equation for exact closure is $\Lambda=0$.

For the analysis put
$$
      \zeta=e^{-i\kappa a_0/\varepsilon}=e^{2\pi i m/n},\qquad
      x=\mu e^{-i\kappa s/\varepsilon},\quad y=\mu e^{i\kappa s/\varepsilon}.
$$
The number $\zeta$ is a primitive $n$th root of unity. Use (4) with **independent complex variables** $x,y$ and arguments
$$
 \begin{split}
       X_i&=x\zeta^i
               \exp\!\left[-\frac{i\kappa}{\varepsilon}
                   \big(\sigma_i-S(e_i,j_i)+S_m\big)\right],\\
       Y_i&=y\zeta^{-i}
               \exp\!\left[\frac{i\kappa}{\varepsilon}
                   \big(\sigma_i-S^+(e_i,j_i)+\overline{S_m}\big)\right].
 \end{split}                                                         \tag{13}
$$
This agrees with the physical arguments at real $s$ and real unknowns.

At $x=y=0$ the solution is $\sigma_i=0$, $c_i=b_m$, and $\Lambda=\bar d_j(b_m)$. For clarity, the equations used for the implicit function theorem are the zero-mean parts of the three difference equations in (12), and three mean equations
$$
            \langle d_s\rangle-a_0=\varepsilon^{-2}\langle d_e\rangle
                  =\varepsilon^{-2}\langle d_\vartheta\rangle=0.
$$
The derivative in the unknowns at $x=y=0$ is uniformly invertible. In the means it is $D M(b_m)$. On the zero-mean lists the forward difference is invertible since $n$ is fixed. The $e,j$ derivatives of their increment equations are perturbations of the forward difference by $O(\varepsilon^2)$. The remaining $\sigma$ equation has just the forward difference on its own variable and a bounded coupling from the two other lists. The two blocks, mean and zero-mean, decouple at the constant list.

There are fixed powers of $\varepsilon$ on which this construction is uniform. For example, restrict all unknowns to distance $\varepsilon^2$ from their central values and take $|x|,|y|\le\varepsilon^8$. Then the exponentials in (13) are bounded and their first derivatives in the unknowns cost at most $C/\varepsilon$. Hence the nonconstant Fourier perturbation in the equations is $O(\varepsilon^6)$ with derivative $O(\varepsilon^5)$ after the mean scalings. The derivatives of the unperturbed equations vary by $O(\varepsilon^2)$ on this ball by (1). Composing with the inverse derivative at the central list and subtracting from the identity gives a contraction into the ball. This proves uniform holomorphic existence and uniqueness there, with $\Lambda(x,y)$ bounded on that bidisk.

On the physical real line, solutions near the central list are unique even on a fixed sufficiently small real neighbourhood. In fact the nonconstant perturbations and their first derivatives there are exponentially small by the regular strip estimates (1), Fourier translation on a narrower strip, and the two mean scalings. The unperturbed equations have bounded second derivatives and the same uniform inverse bound as above. The physical solution from the bidisk is real by conjugation and uniqueness. Thus the fixed-neighbourhood uniqueness applies to it.

A cyclic relabeling sends $(x,y)$ to $(\zeta x,\zeta^{-1}y)$, preserving $\Lambda$ and $\beta$ and shifting the lists by one. The last-index step is valid because $n a_0=(nk-m)\Delta$ is an integer multiple of the section step. This gives exact equivariance by uniqueness. In particular
$$
                   \Lambda(x,y)=\sum_{r,l\ge0}\lambda_{rl}x^r y^l,
                   \qquad \lambda_{rl}=0
                                  \ \text{unless}\ r-l=0\bmod n .     \tag{14}
$$
The same restriction holds for any cyclically invariant analytic function of the solution. The nonconstant real phase dependence thus starts at degree at least $n$. We next prove that it starts **exactly** there.

## 4. The resonant coefficient

Put $y=0$ and formally substitute $x=\ell t$. All calculations in this section use Taylor coefficients of degree at most $n$ in $t$. This is a calculation in a finite polynomial quotient, with **no** evaluation of the implicit solution outside its small bidisk. Bounds and limits of truncated series mean coefficientwise bounds and limits. A superscript $[h]$ denotes a coefficient of $t^h$.

For a periodic list built equivariantly from the solution, the coefficient of degree $h$ at site $i$ equals its coefficient at site zero times $\zeta^{ih}$. Thus in degrees $1,\ldots,n-1$ all such lists have zero mean, while $\beta$ and $\Lambda$ are constant through those degrees. In degree $n$ the lists are constant across sites. Through degree $n-1$ write
$$
      u_i=(e_i-e_m)/\varepsilon,\qquad v_i=(j_i-j_m)/\ell,\qquad
      w_i=\frac{\sigma_i-S(e_i,j_i)+S_m}{\varepsilon},\qquad
      V_i=t\zeta^i\exp(-i\kappa w_i).
$$
All three scaled lists have zero constant term. In particular $X_i=\ell V_i$. We will show they have bounded coefficients through degree $n-1$, and that in positive degrees through that order
$$
 \begin{split}
     u_{i+1}-u_i&= A_m V_i + o(1),\\
     v_{i+1}-v_i&= B_m V_i + o(1),\\
     w_{i+1}-w_i&=-p'\,u_{i+1}+o(1).                                 \tag{15}
 \end{split}
$$
The $V_i$ on the right at degree $h$ only use the $w_i$ through degree $h-1$.

Here are the induction details. Suppose all lower positive degrees have the stated bounds, vacuously at $h=1$. For the $e,j$ equations the perturbation in (4) is evaluated as $D^-(\ell V_i,c_i)$. Its degree $h$ uses only lower degrees of all unknowns and yields $\varepsilon A_m V_i^{[h]}+o(\varepsilon)$ and $\ell B_m V_i^{[h]}+o(\ell)$ respectively. Indeed the higher powers in (4) have at least one further factor $\ell$, and variations of the coefficients cost $O(\ell)$ relative to the uniform bounds, by holomorphy and the lower-degree induction. The mean functions $\bar d_e,\bar d_j$ have derivatives of every fixed order bounded by $C\varepsilon^2$. At this degree their terms linear in the unknown coefficients after scaling by $1/\varepsilon$ or $1/\ell$ form an $o(1)$ matrix on $(u_i^{[h]},v_i^{[h]})$. The terms of order two or higher in lower-degree perturbations are $o(1)$ as well. The forward difference is invertible on the zero-mean lists, so both coefficients are bounded and the first two relations follow.

For the third relation it is necessary to retain the outgoing arguments in (6). Using (12) with $y=0$ gives the exact identity of series
$$
 \begin{split}
  \varepsilon(w_{i+1}-w_i)
     ={}&\tau-a_0-p(e_{i+1})+\varepsilon U_m(\ell V_i,c_i)\\
        &+S(e_{i+1},j_{i+1}+\Lambda)-S(e_{i+1},j_{i+1}).
 \end{split}                                                         \tag{16}
$$
Here (6) applies as an identity of holomorphic functions for the series with just $X_i$ present. In the positive degrees under consideration $\Lambda$ can be replaced by its constant value $\bar d_j(b_m)=O(\varepsilon^2)$, so the last difference is $O(\varepsilon^2)$ in those degrees. The positive-degree coefficients of $U_m$ are $O(\ell)$ because its derivatives are bounded, the $e,j$ coefficients at the current degree have just been controlled, and $\ell V_i$ uses only lower degrees of $w_i$. As $p$ is linear, division by $\varepsilon$ gives the third relation of (15) and bounds the coefficient of $w_i$ by the forward difference inverse. This closes the induction. In particular the apparent first-order phase displacement from a change in $j$ has canceled.

### A positive recursion

Let $V_h$ denote the coefficient of $t^h$ at site zero of $V_i$, and $w_h$ that of $w_i$. Taking the difference of the third relation in (15) at adjacent sites and using the first yields for $1\le h<n$
$$
         w_h=\frac{p' A_m}{2-2\cos(2\pi m h/n)}\, V_h+o(1).
$$
The denominators are strictly positive by coprimality. Moreover
$$
             V_h=[t^{h-1}]
              \exp\left(-i\kappa\sum_{l=1}^{h-1}w_l t^l\right)
                                  \quad(1\le h\le n).
$$
Consequently, with $C_m=-i\kappa p'A_m$,
$$
             V_h=C_m^{\,h-1}v_h+o(1),\quad
             v_1=1,\qquad
             v_h=[t^{h-1}]
                \exp\left(\sum_{l=1}^{h-1}
                     \frac{v_l\, t^l}{2-2\cos(2\pi ml/n)}\right).       \tag{17}
$$
This follows inductively since every term of degree $h-1$ acquires the common factor $C_m^{h-1}$. Each $v_h$ is strictly positive, already from repeated use of the linear term in the exponential. Only finitely many residue classes of $m\bmod n$ occur. By (5), $|V_n|$ is therefore bounded above and away from zero. This is the discrete resonance that survives the composition of the $n$ passages.

### Eliminating the three means

In degree $n$ we do not need bounds analogous to (15). At this degree write $b^{[n]}$ for the common coefficient of $c_i$ and $s_n,e_n,j_n,\vartheta_n$ for the source coefficients of the four mean changes with their terms linear in $b^{[n]}$ removed. Explicitly for a component $d_a$ its source is
$$
                    \langle d_a\rangle^{[n]}
                                  -D\bar d_a(b_m)b^{[n]}.
$$
Every occurrence of $X_i$ has the extra factor $t$, so no degree-$n$ coefficient of $w_i$ or $c_i$ can occur in the nonconstant part of (4) at this order. In the part $\bar d$ the only dependence on degree-$n$ unknowns is the subtracted linear term. The lower-degree bounds, (1), (4) and (5) now give
$$
 \begin{aligned}
        s_n&=O(\ell),& e_n&=O(\varepsilon),&
        \vartheta_n&=O(\ell),& j_n&=\ell B_m V_n+o(\ell).              \tag{18}
 \end{aligned}
$$
For the last equality, the index-one term from (4) contributes $\ell B_m V_n$ at every site since $\zeta^{in}=1$. All other terms, including parameter variations, have a further factor $\ell$. In the means the Taylor terms of degree at least two in the parameter deviations use at least two $O(\ell)$ factors. The $e$ component also has its improved factor $\ell$ in the nonconstant terms.

The three mean equations in (12) give exactly
$$
        D M(b_m)b^{[n]}=-(s_n,\varepsilon^{-2} e_n,
                                       \varepsilon^{-2}\vartheta_n)^T .
$$
The $j$ equation thus yields
$$
 \begin{split}
      \ell^n \lambda_{n0}
         =\Lambda^{[n]}
         &= j_n-L_m(\varepsilon^2 s_n,e_n,\vartheta_n)^T\\
         &= \ell B_m V_n+o(\ell) .                                   \tag{19}
 \end{split}
$$
In the second line we used (3) and (18). In particular the large possible degree-$n$ change in the axis ratio is harmless because the coefficient of $\vartheta_n$ tends to zero. It follows that
$$
                          |\lambda_{n0}|\asymp \ell^{1-n}.
$$

## 5. Counting the roots and the shapes

The bidisk of Section 3 gives $|\lambda_{rl}|\le C(C\varepsilon^{-8})^{r+l}$ by Cauchy's formula. On substituting $x=\mu e^{-i\kappa s/\varepsilon}$, $y=\bar x$ in (14), the terms of total degree at least $n+1$ therefore have size at most $C_n(C\varepsilon^{-8}\mu)^{n+1}$ in $C^2$ in the variable $nms$. The exponential decay of $\mu$ makes this $o(\ell^{1-n}\mu^n)$. In degrees through $n$, the only nonconstant terms are the conjugate pair with coefficients $\lambda_{n0},\lambda_{0n}$. Thus $\Lambda$ on the real line has period $\Delta/n$, and after removing a constant and dividing by its first harmonic amplitude it is a cosine of some phase plus a term tending to zero in $C^2$ on one period. As in Section 6 of [SinglePass.md](SinglePass.md), Rolle's theorem gives at most two distinct roots modulo $\Delta/n$.

We finish by checking the correspondence needed for the upper bound. Every candidate profile has a section with mean phase near zero modulo $\pi$ at large $m$ and lies near the selected averaged orbit, by the same selection and period arguments as in Section 2 of [SinglePass.md](SinglePass.md). The rotation parameter satisfies $\beta\to0$ by [ExponentialPitch.md](ExponentialPitch.md). In chart $K$ the $n$ states separated by $k$ fast periods, with $\pi$ subtracted from the phase lift at each passage, stay near the central parameters and have small $s_i$ if the initial section was chosen sufficiently near zero. After these $n$ passages the state differs from the starting one by exactly the $s$ shift $(nk-m)\Delta=n a_0$, with the same invariants and angle. Indeed the original profile returns after $m$ fast periods with $\alpha$ increment $n\pi$ and axis angle increment zero, and the remaining bounded number $nk-m$ of forward or backward sections acts by the exact chart translation. These lift increments follow from convergence to the limiting oscillator as in [MirrorDefect.md](MirrorDefect.md). Taking $s=\langle s_i-i a_0\rangle$ therefore realizes the candidate in (12) with $\Lambda=0$. The fixed-neighbourhood uniqueness there applies.

A phase-section shift by one changes this mean label by $\Delta$, leaving the same shape. For small real shifts by integer multiples of $\Delta$ this follows by (2) of [SinglePass.md](SinglePass.md) along the finite list, choosing the initial label inside a smaller rectangle. Thus one may first place the mean label in an interval of length $\Delta$ about zero. A cyclic relabeling changes it by $a_0$ since the last site continues with shift $n a_0$. This again gives the same shape, resetting the cyclic angle origin by a plane rotation. The subgroup generated by $a_0$ and $\Delta$ is precisely $(\Delta/n)\mathbb Z$ because $\gcd(m,n)=1$. The required additional shifts after reducing to one $\Delta$ interval are bounded in number for fixed $n$ and keep the list inside the chart. Thus candidates with labels equal modulo $\Delta/n$ must coincide up to the allowed identifications by uniqueness of the list, the initial angle convention, and uniqueness of the differential equation.

We obtain at most two non-short shapes. The two mirror solutions of [ThreeShapes.md](ThreeShapes.md) give this lower bound, and the previously classified short family supplies the third. This proves the theorem.

## 6. A quantitative estimate independent of the residue class

One can replace the last finite-residue-class argument of Section 4 by an explicit inequality. Set $d_j=2-2\cos(2\pi m(j+1)/n)$. For $j<n-1$ one has $0<d_j\le4$. Consider the leading coefficients $x_k=C_m^k v_{k+1}$, indexed from zero. Their generating series through degree $n-1$ is the exponential of the series with coefficients $C_m x_j/d_j$ in degree $j+1$, by (17). Differentiating this identity and equating coefficients of degree $k$ gives
$$
  x_0=1,\qquad
  (k+1)x_{k+1}=C_m\sum_{j=0}^k\frac{j+1}{d_j}\,x_j x_{k-j},
  \qquad k<n-1 .
$$
Writing $x_k=C_m^k r_k$, the recurrence can be solved with real $r_k\ge4^{-k}$ even when $C_m=0$. Indeed each of the $k+1$ summands after factoring out the common power is at least $4^{-k-1}$ by induction. Thus
$$
                 |x_{n-1}|\ge (|C_m|/4)^{n-1}.
$$
For fixed $n$, the approximation in (17) therefore gives the required lower bound on $|V_n|$. This inequality itself supplies no uniform bound on the errors in (15) when $n$ grows.

Lean proves [positivity for the coprime angles](../../SolitonClassification/CoprimeCosine.lean) and [the lower bound for this complex recurrence](../../SolitonClassification/Resonance.lean). The proof of (15) and the identification of the leading recurrence are written arguments. The [bound on the number of roots](../../SolitonClassification/TwoExtrema.lean) from [SinglePass](SinglePass.md) applies after rescaling the angle in Section 5 to period $2\pi$. For the two separate finite checks run **python -B verify_inner_modes.py** and **python -B verify_energy_modes.py** with assertions enabled in this directory. The latter uses the former as a module. The [first check](verify_inner_modes.py) controls the original phase, and the [second check](verify_energy_modes.py) controls the smaller energy change by estimating a weighted remainder after subtraction of the two leading harmonics. See the [Lean audit record](MultiplePassVerification.json) for the additional formal results.
