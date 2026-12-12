# The smaller energy change at a complex passage

For more than one passage the leading change in $J$ moves the next complex section, but also changes the location of the trajectory by the same amount. The smaller change in $E$ affects the period of the limiting motion. We compute its first harmonic here.

Use [InnerObstruction.md](InnerObstruction.md) and [InnerScattering.md](InnerScattering.md), including their variables $\phi,q,z,r,G,g,f,H,\kappa,P$. All square roots of $z$ use the branch with $-\pi<\arg z<0$ along the scattering trajectory. Put
$$
      B_0=\frac{1-g^2}{2}-\frac{2g}{c},\qquad
              A(q(\phi))=B_0(\phi)/f(\phi),\qquad c=3\gamma .
$$
Here $\gamma=\overline{U^2/2}$ is the phase mean for the unit oscillator. The inverse contour of Section 2 of the inner obstruction proof makes $A$ analytic on the same domain as $H$, since $dq/d\phi=3 f/4$ does not vanish there. It has zero mean in $q$ by the contour rule and $\overline{g^2}=-1/3$, $\overline g=\gamma$. The latter two equalities follow from $G'=-(1+3g^2)/4$ and $g=U^2/2+iU'$.

For large $\operatorname{Im}I$ take the trajectory with incoming phase $I$ of the inner scattering theorem. Normalize the amplitude by $r_{\rm in}=1$ and set
$$
        \mathcal J(I)=\int_{-\infty}^{\infty}
               \frac{\sqrt r\,A(q)}{\sqrt z(1-H(q)/z)}\,dq .           \tag{1}
$$
Choose $\sqrt r$ near one. This is possible since the constant multiplier from that theorem gives
$$
                  r=-1/((1-H/z)\partial_I z)=1+O(1/\operatorname{Im}I)
$$
uniformly on the two half-lines, using the two integral representations and $F_{\rm sc}'(I)=1+O(e^{-\kappa\operatorname{Im}I})$ for the scattering map. Here and below it suffices to work with real parts of $I$ in a bounded period range.

**Theorem.** The integral converges separately at the two ends, is holomorphic and $P$ periodic, and satisfies
$$
       \mathcal J(I)=\frac{2\pi i\,A_1}{\sqrt{\pi i\kappa}}\,
                         e^{i\kappa I}+O(e^{-2\kappa\operatorname{Im}I}),
                      \qquad |A_1|> .16 .                             \tag{2}
$$
The square root in this coefficient has argument $\pi/4$. A [second finite integer certificate](verify_energy_modes.py) is used for the nonzero bound. Run it with Python 3 in the directory containing [verify_inner_modes.py](verify_inner_modes.py).

## 1. Relation with the energy

We record the origin of (1). Use the layer scaling of Section 5 of [SinglePass.md](SinglePass.md), with $P_+=\ell p$, $P_-=r$, $\ell=\sqrt\varepsilon$ and $C_0=-Y_*/2\ne0$. For a compact range of the inner variable $\phi$ measured from a fast period, the differential of $E/\ell$ tends to
$$
       d(pr)+\frac{Y_*}{c}\,\frac{r g}{pr-C_0G/p}\,d\phi .            \tag{3}
$$
In fact $E=P_+P_-+Y_+Y_-/c$. In the layer the $\phi$ derivative of $Y_+$ is $O(\ell^2)$ and that of $Y_-/\ell$ tends to $rg/(pr-C_0G/p)$ by (3) of [MirrorDefect.md](MirrorDefect.md). Only the derivative of $E/\ell$ is used. The constant part of $E$ need not be small.

Let $Z=p^2r/C_0$, $z=3Z/4$. By the scalar and amplitude equations of [InnerObstruction.md](InnerObstruction.md),
$$
       (pr)'/(pr)=\frac{f+G'}{2(Z-G)},\qquad f+G'=1-g^2 .
$$
Consequently (3) equals
$$
              pr\,\frac{B_0}{Z-G}\,d\phi
           =  pr\,\frac{A(q)}{z-H(q)}\,dq .
$$
For an incoming amplitude $r_*\ne0$, $pr$ is a choice of square root of $(4C_0/3)zr$. Hence the integral of (3) is (1) multiplied by a fixed nonzero square root of $4C_0r_*/3$, with sign determined by the incoming branch. No sign choice affects nonvanishing. The contour change from real $\phi$ to real $q$ is justified in Section 4 below.

## 2. Recursion for an energy primitive

Write $H'$ for the $q$ derivative and seek a primitive of the integrand of (1) along trajectories in the form $\sqrt r\,\Psi(q,z)$. Since $r_q/r=H'/(z-H)$, the equation is
$$
     \partial_z\Psi+(1-H/z)\partial_q\Psi+\frac{H'}{2z}\Psi
                       =z^{-1/2} A .                                \tag{4}
$$
Substitute a formal expansion $z^{-1/2}\sum_{n\ge0}h_n(q)z^{-n}$ and write $b_n=h_n'$, $d_n=n+1/2$. Then
$$
 \begin{split}
           b_0&=A,\qquad b_{n+1}=d_n h_n+H b_n-H' h_n/2,\\
           h_n&=D b_n-\frac{3}{2d_n}\langle H b_n\rangle .
 \end{split}                                                        \tag{5}
$$
Here $D=\partial_q^{-1}$ on the zero-mean subspace, with zero-mean output. The second equation follows by requiring that $b_{n+1}$ have zero mean and integrating by parts. In particular no constant of integration remains free.

Let $P_0$ in this section denote projection onto zero mean, and put
$$
     V_n=\frac{\kappa^n\Gamma(1/2)}{\Gamma(n+1/2)} b_n,\qquad
     \mathsf D=\kappa D,\qquad
     K=\kappa P_0(H-\tfrac12 H'D),\qquad
     L u=\tfrac34\kappa H'\langle H u\rangle ,
$$
where functions acting as operators denote multiplication. Equation (5) becomes
$$
               V_{n+1}=(\mathsf D+K/d_n+L/d_n^2)V_n .                \tag{6}
$$
We prove that
$$
             A_1=\lim_{n\to\infty}(-i)^{-n}\widehat V_n(1)
                 \quad\text{exists with}\quad |A_1|>.16.             \tag{7}
$$

Work in $L^2(dq/P)$. Section 5 gives
$$
 \kappa<.85,\quad \|(1-\mathsf P)V_{60}\|_2<.15,\qquad
               .79<|\widehat V_{60}(\pm1)|<.80,                     \tag{8}
$$
where $\mathsf P$ is orthogonal projection to frequencies $\pm1$.

We estimate $H,H'$ analytically on the real $q$ circle. In the strip $|\operatorname{Im}\phi|\le .275$, the bound of Section 2 of [InnerObstruction.md](InnerObstruction.md) gives $|g|\le (\sqrt2+.275)/(\sqrt2-.275)<1.49$, hence $|G|/4\le\sqrt{1.49+1.49^3}/8<.275$. The same deformation from the identity therefore places the inverse of every real $q$ in this smaller strip. Thus
$$
 \|H\|_\infty<.83,\qquad
 \|H'\|_\infty\le 3(1+3\cdot1.49^2)/(15-3\cdot1.49^2)<2.8.
$$
In the last inequality use $H'=3(1-1/P_\phi)$ with $P_\phi=dq/d\phi$. In particular $\|P_\phi^{-1}\|_\infty\le16/(15-3\cdot1.49^2)<2$ on this inverse contour. Since $\|D\|\le1/\kappa$, it follows that $\|K\|<2.11$ and $\|L\|<1.49$. For $n\ge60$ the perturbation in (6) has norm at most $2.14/n$. The first block of $K$ has zero diagonal because both $H,H'$ have zero mean.

As in Section 4 of [InnerObstruction.md](InnerObstruction.md), put $a_n=\|\mathsf P V_n\|_2$ and $r_n=\|(1-\mathsf P)V_n\|_2$. The first block of $\mathsf D K+K\mathsf D$ vanishes since $\mathsf D$ has multipliers $-i/j$. Thus
$$
 \begin{aligned}
    r_{n+1}&\le .536 r_n+2.14 a_n/n,\\
    \|\mathsf P V_{n+2}+\mathsf P V_n\|_2&\le
                            9.7 a_n/n^2+3.3 r_n/n .                 \tag{9}
 \end{aligned}
$$
For the first component of the second bound the linear $K$ terms contribute at most $2.11/n^2$ by cancellation, the $L$ terms $2.98/n^2$, and the product of the perturbations $2.14^2/n^2$. For the other component use $2.14/n+1.07/n+2.14^2/n^2$ directly.

At index 60 we have $a_{60}<1.14$, $r_{60}<.15$ and $\|V_{60}\|_2<1.15$. The first one-step error is less than $.042$, and $r_{61}<.15$. On a finite range from 60 where $a_n\le2$, (9) gives $r_{n+2}\le.536^2 r_n+6.58/n$ whenever both steps are available. For each parity separately,
$$
 \sum n^{-2}\le 1/3600+1/120<.008612,\qquad
 \sum r_n/n\le(.15/60+6.58\cdot.008612)/(1-.536^2)<.084.
$$
The first sum uses the integral of $x^{-2}$ on the mesh of spacing two. For the second sum, shift the recurrence by two and bound the new denominators below by the old ones. The sum of the two-step errors for either parity is bounded by $19.4\cdot .008612+3.3\cdot.084<.445$. This closes $a_n<2$ by induction since $1.14+.042+.445<2$. Thus $\mathsf D_1^{-n}\mathsf P V_n$, where $\mathsf D_1$ is the restriction to the first block, converges on each parity. The two limits agree by the vanishing one-step error, since $r_n$ is bounded by (9). Each limiting component has magnitude greater than $.79-.445-.042>.30$. This proves (7) with room to spare.

## 3. A half-power Borel integral

Use the Fourier Banach algebra and cuts of Sections 1–2 of [InnerScattering.md](InnerScattering.md). In particular $D$ and the other operators in (6) are bounded on a sufficiently small exponentially weighted Fourier space. Use the branch of $\sqrt\zeta$ positive on the positive real axis and continued through the upper half-plane. Set
$$
      B=\sum_{n\ge0}\frac{b_n\zeta^{n-1/2}}{\Gamma(n+1/2)},\qquad
      W=\sum_{n\ge0}\frac{h_n\zeta^{n-1/2}}{\Gamma(n+1/2)} .
$$
These converge after removing the factor $\zeta^{-1/2}$ in a neighbourhood of zero. Indeed (6) gives an exponential bound for $V_n$ in the algebra, and actually a polynomial bound since $\|\mathsf D\|\le1$. Let $U=\int_0^\zeta B$ and $V=\int_0^\zeta\langle W\rangle$. Equation (5) gives
$$
 \begin{split}
    W&=DB-\frac{3}{2\zeta}\langle H U\rangle,\qquad \partial_q W=B,\\
    B-\zeta W&=\frac{A}{\sqrt{\pi\zeta}}+H U
                              -\tfrac12 H'(D U+V).
 \end{split}                                                        \tag{10}
$$
After projection to zero mean the second equation reads
$$
      (1-\zeta D)U'=\frac{A}{\sqrt{\pi\zeta}}
              +P_0(HU-\tfrac12 H'D U)-\tfrac12 H' V,\qquad
            V'=-\frac{3}{2\zeta}\langle H U\rangle ,
$$
where the derivatives of $U,V$ are in $\zeta$. It is a linear equation away from zero and $\zeta=ij\kappa$, $j\ne0$. The ray bounds of the inner scattering proof give growth at most exponential on each of the two rays $\theta_R,\theta_L$ there. At $\zeta_0=i\kappa$ the additional row for $V$ is regular. The singular residue operator of the augmented system for $(U,V,1)$ has image in the first positive frequency of $U$ and has square zero, since $K$ has zero diagonal there. Thus the same logarithmic substitution as in Section 2 of that proof applies. In the notation $t=\zeta-\zeta_0$ it gives
$$
     B=\frac{c_1 e^{i\kappa q}}{t}+O(1+|\log |t||^2),\qquad
     W=\frac{c_1 e^{i\kappa q}}{i\kappa t}+O(1+|\log |t||^2).
$$
To compute $c_1$ take $\zeta=i\kappa x$ for $0<x<1$. The first Fourier coefficient of $B$ is
$$
            \frac1{\sqrt{\pi i\kappa x}}
                \sum_{n\ge0} (-i)^{-n}\widehat V_n(1)x^n .
$$
The limit after multiplication by $1-x$ is $A_1/\sqrt{\pi i\kappa}$ by (7), so $c_1=-i\kappa A_1/\sqrt{\pi i\kappa}$.

Define $\Psi_R,\Psi_L$ as the Laplace integrals of $W$ along the two rays in Section 3 of [InnerScattering.md](InnerScattering.md), without the additive term $q-z$. They solve (4) by (10) and integration of the primitives, using that the Laplace integral of $1/\sqrt{\pi\zeta}$ is $1/\sqrt z$ on the indicated branches. The latter identity follows from the ordinary Gaussian integral and continuation, since $\arg z+\theta_j\in(-\pi/2,\pi/2)$ in the respective sectors. Their size is $O(|z|^{-1/2})$ in smaller cones by the integrable singularity at zero and the exponential ray bounds. The same contour deformation as there, now with a vanishing $O(\sqrt\delta)$ contribution on a circle of radius $\delta$ at zero, gives
$$
   \Psi_R-\Psi_L=
       -\frac{2\pi i A_1}{\sqrt{\pi i\kappa}}e^{i\kappa(q-z)}
                                   +o(e^{\kappa\operatorname{Im}z})  \tag{11}
$$
as $\operatorname{Im}z\to-\infty$ for bounded real part of $z$ and real $q$. The deformation does not cross the cut of $\sqrt\zeta$.

## 4. The actual energy integral

Integrate (4) along the trajectory of (1) on the negative and positive $q$ half-lines, using the left and right primitive respectively. The endpoint terms at infinity vanish by the preceding bounds. Therefore (1) converges with
$$
               \mathcal J(I)=\sqrt{r(0)}\,(\Psi_L-\Psi_R)(0,z(0)).
$$
This proves holomorphy and, by (11), gives the first term of (2) with a little-oh error relative to $e^{-\kappa\operatorname{Im}I}$, since $z(0)=-I+O(1/\operatorname{Im}I)$. Translation of $q$ by $P$ under $I\mapsto I+P$ preserves the whole integral and its branch choices. As in Section 4 of the scattering proof, the removable singularity in $e^{i\kappa I}$ gives the remainder stated in (2).

The integral is unchanged on the image of the real $\phi$ line under $q=\phi+G/4$. Indeed the bounded family of connecting paths from Section 5 of [SinglePass.md](SinglePass.md) continues the trajectory and the amplitude ratio there. The branches of the square roots remain in their prescribed neighbourhoods since $\operatorname{Im}I$ is large, $z$ changes by a bounded amount along each path, and $r$ changes by a factor $1+O(1/|z|)$. The integrand is holomorphic along this deformation. On the two short paths at finite truncation endpoints $\pm T$ its integral has size $O(T^{-1/2})$ as $T\to\infty$, proving invariance by integration around the truncated strip. Equivalently one can differentiate the integral in the path parameter using the commuting equations for $z$ and $r$ along the paths. This proves the assertion about (3).

## 5. Finite certificate for (8)

The script [verify_energy_modes.py](verify_energy_modes.py) uses the validated oscillator, the weight $(3/2)^{|j|}$ and the integer error arithmetic from Sections 5–6 of [InnerObstruction.md](InnerObstruction.md) throughout. It needs no estimate of a squared norm on a deformed contour.

Here write $P_\phi=dq/d\phi=1-(1+3g^2)/16$, $G=-i G_0$, $H(q(\phi))=-i H_0$ with $H_0=3G_0/4$. In this section the letter $P$ by itself continues to denote the oscillator period. The function
$$
               U_0=\frac{d}{d\phi}H(q(\phi))=3(P_\phi-1)
$$
has real Fourier coefficients, as do $P_\phi,H_0$. We use $J_0$ for the multiplier $1/j$ on nonzero Fourier indices and zero on the constant. Store $W_n$ by
$$
                P_\phi V_n(q(\phi))=(-i)^n W_n .
$$
Then $W_0=3 B_0/4$. The recursion actually computed is
$$
 \begin{aligned}
  T_n&=J_0 W_n-[P_\phi J_0 W_n]_0
                            -\frac{3\kappa}{2n+1}[H_0 W_n]_0,\\
  W_{n+1}&=P_\phi T_n+
             \frac{2\kappa H_0 W_n-U_0T_n}{2n+1}.
 \end{aligned}
$$
Indeed $(-i)^{n+1}T_n$ is $h_n$ multiplied by $\kappa^{n+1}\Gamma(1/2)/\Gamma(n+1/2)$ and composed with $q(\phi)$. The first two terms encode the primitive of zero $q$ mean. The last term is its constant correction in (5). The second line follows by multiplying the first line of (5) by the normalization of $V_{n+1}$ and $P_\phi$.

For $j=\pm1$ the certificate uses
$$
               \widehat V_n(j)=(-i)^n
                        [W_n\exp(-j\kappa G_0/4)]_j
$$
by contour change. The exponential uses degree 20 and the error bound $3/21!$ for argument norm at most one. To bound the higher modes, put
$$
    c_j=[W_{60}\exp(-j\kappa G_0/4)]_j,\qquad
    R=W_{60}-P_\phi\sum_{j=\pm1} c_j e^{ij\kappa\phi}\exp(j\kappa G_0/4).
$$
The last integer test verifies $\|R\|_*<.06$. The correction removes the first two harmonics in the actual $q$ coordinate, since $e^{ij\kappa q(\phi)}=e^{ij\kappa\phi}\exp(j\kappa G_0/4)$. By analytic continuation,
$$
 R(\phi)=P_\phi\big((1-\mathsf P)V_{60}\big)(q(\phi)).
$$
The inverse contour for real $q$ has $|\operatorname{Im}\phi|<.275$ and $e^{.275\kappa}<3/2$. Thus the weighted norm bounds $|R|$ on it. The pointwise bound on $1/P_\phi$ in Section 2 gives $r_{60}\le 2\|R\|_*<.12<.15$, proving (8). This step avoids interchanging complex contour change and conjugation, which would in general give an incorrect squared norm.
