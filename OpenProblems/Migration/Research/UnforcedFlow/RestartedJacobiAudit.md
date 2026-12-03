# Common physical time and the normal variations of restarted elastic flows

This proof audits the geometric step of the finite-time migration calculation. Its quantitative conclusions require the strict inequalities for **every** numerical subinterval in the corrected reference. A partially checked time table supplies only its corresponding prefix.

## The closed reference and its physical forcing

Write \(\langle f\rangle=(2\pi)^{-1}\int_0^{2\pi} f(x)\,dx\). Let \(D\) multiply the nonzero Fourier mode \(k\) by \(1/(ik)\), with zero constant mode. Given the real angular polynomial \(\theta(\xi,x)\) in the reference time \(\xi\), set \(E_0=e^{i\theta}\), \(g=\langle E_0\rangle\), \(v=\theta_x\), \(w=v_x\), \(j=w_x\), \(f=j+v^3/2\) and
\[
 U=D(w^2-v^4/2)-vw,\qquad \lambda=\langle vf\rangle,\qquad
 R=\theta_\xi+f_x-Uv .
\]
Define the ideal radius and center by \(\rho_\xi=\rho\lambda\) and \(C_\xi=\rho\langle UE_0\rangle\). One can use this equation for both components of the center while certifying only the vertical component for the separation problem. The closed reference is \(X=C+\rho D E_0\), and its physical clock is \(t'(\xi)=\rho^4\). The actual radius determined by its length is \(\rho\langle |E_0-g|\rangle\).

With \(B=-fiE_0+UE_0\), direct differentiation gives \(B_x=(-f_x+Uv)iE_0+\lambda E_0\). The periodic elastic stress has derivative \((v^2E_0/2+wiE_0)_x=fiE_0\), even if \(g\ne0\). Consequently
\[
 (\rho g)_\xi=\rho\langle iE_0R\rangle,\qquad
 X_\xi=\rho[B+D(iE_0 R)] .
\]
This identity accounts for translation, closure projection and reference clock simultaneously.

For its actual unit normal \(\widetilde N=i(E_0-g)/a\), put \(a=|E_0-g|\), \(e=1/a\), \(A=1-\operatorname{Re}(E_0\bar g)\), \(b=A/a^3\), \(d=A/a\). The true scaled curvature is \(\rho\tilde k=vb\) and the true arclength derivative is \((e/\rho)\partial_x\). Regard \(e,b\) as functions of \(\theta\) at a fixed time. It follows that
\[
\begin{split}
 \rho^3(X_t\cdot\widetilde N+\widetilde F)
  ={}&D(iE_0R)\cdot\widetilde N +U(E_0\cdot\widetilde N)
    +(e^2b-d)j\\
   &+(ee_\theta b+3e^2 b_\theta)vw
    +\big(ee_\theta b_\theta+e^2 b_{\theta\theta}+(b^3-d)/2\big)v^3 .
\end{split}
\]
For \(|g|\le.01\), the coefficient bounds on the last four terms \(U,j,vw,v^3\) are \(1.02|g|,7|g|,16|g|,12|g|\). In particular, if \(l=.99,M=1.01\), then \(|e_\theta|\le |g|/l^3\), \(|b_\theta|\le C_1|g|\), \(|b_{\theta\theta}|\le C_2|g|\), where \(C_1=l^{-3}+3M l^{-5}\), \(C_2=C_1+.01(6l^{-5}+15M l^{-7})\). For the remaining cubic coefficient use \(|b^3-d|\le |g|M l^{-9}(M+1+8M^7)\). These are precisely the rational estimates checked in the geometric source program. In \(L^2(d\tilde s/(2\pi))\), multiplication by \(\rho\sqrt{\rho(1+|g|)}\) bounds the launch-parameter source \(X_\xi\cdot\widetilde N+t'(\xi)\widetilde F\).

For an angular residual band supported on \(|k|\ge m\), two product differentiations yield
\[
 D(E_0R)=P(E_0DR)-P((E_0)_x D^2R)+D((E_0)_{xx}D^2R),\qquad P=1-\langle\cdot\rangle .
\]
Thus its direct source has \(L^2\) norm at most
\([m^{-1}+(\|v\|_\infty+2\|(E_0)_{xx}\|_2)m^{-2}]\|R\|_2\). The last term uses \(\|D\|_{L^1\to L^2}\le\pi/\sqrt3<2\), on normalized angular measure. The mean source is at most \(\|(E_0)_{xx}\|_2m^{-2}\|R\|_2\). One may also use the elementary bound one in both gains. The time-polynomial inverse estimate must be applied to each residual band *before* multiplication by \(E_0\), since \(E_0\) need not be polynomial in time.

## The family at one physical time

At a common reference end time \(\xi\) take
\[
  Y_{\xi,\sigma}=\Phi_{\,t(\xi)-t(\sigma)}(X(\sigma)),\qquad 0\le\sigma\le\xi ,
\]
where \(\Phi\) is geometric free elastic evolution. Then \(Y_{\xi,0}\) is a single actual free flow from the **exactly closed projected reference** \(X(0)\) and \(Y_{\xi,\xi}=X(\xi)\). The derivative with respect to \(\sigma\) at fixed physical \(t(\xi)\) is the homogeneous linearized evolution applied to the launch variation \(X_\sigma-t'(\sigma)\mathcal V(X)\), where \(\mathcal V=-FN\). This follows by differentiating the autonomous flow composition law. It holds modulo tangential reparametrization, which does not modify the normal launch component. Keeping each member's own normalized clock fixed while taking the family derivative would add a generally nonzero normal term from the endpoint physical time. The member's new clock is used only *after* the physical variation has been taken.

Write \(Z=Y_\sigma\cdot N\), \(W=Y_\sigma\cdot T\) and \(l\) for physical arclength. For \(Y_t=-FN+\Lambda T\), variations satisfy
\[
\begin{split}
 \delta k &=Z_{ll}+k^2 Z+W k_l,\qquad [\delta,\partial_l]=(kZ-W_l)\partial_l,\\
 \delta F &=Z_{llll}+\tfrac52 k^2 Z_{ll}+5 k k_l Z_l+
       (3k_l^2+4kk_{ll}+\tfrac32k^4)Z+W F_l,\\
 Z_t &=-\delta F+W F_l+\Lambda Z_l.
\end{split}
\]
Indeed \(\delta T=(Z_l+kW)N\) and \(N_t=(F_l-k\Lambda)T\), which cancel both terms involving \(k\Lambda W\). For uniform arclength angle \(x\) on this member, put \(r_0=L/(2\pi)\), \(d\tau=dt/r_0^4\), \(v=r_0 k,w=v_x,j=w_x,U=r_0^3\Lambda\). Choose the zero-mean tangential speed in this time gauge, giving \(U=D(w^2-v^4/2)-vw\). In physical length units \(Z\) then solves
\[
 Z_\tau=-Z_{xxxx}-\tfrac52 v^2 Z_{xx}+(U-5vw) Z_x-
           (3w^2+4vj+\tfrac32v^4)Z .
\]
The coefficient of \(Z\) needs no derivative of \(U\) or of \(r_0\). In the localization of the physical \(L^2\) growth estimate, the varying measure contributes \(\tfrac12 kF Z^2\) after tangential transport is integrated by parts. If \(|\log(r_0/(\rho\langle a\rangle))|\le.001\) and \(|g|<10^{-9}\), then \(.99<d\tau/d\xi=(\rho/r_0)^4<1.005\).

## Endpoint curvature and coordinate registration

The time gauge above is used in the heat estimate. At fixed terminal physical time one can separately register the family in its **launch parameter** by solving the circle ODE \(\phi_\sigma=-(W/|Y_u|)\circ\phi\), starting from the reference member at \(\sigma=\xi\) and going backwards. This yields pure normal variation, integrates the actual path-norm \(\|Z\|_{L^2(dl)}\), and leaves each image unchanged. The canonical zero-mean time gauges and the arclength coordinates of this registered family differ at a fixed slice by a spatial translation after setting \(dl=r_0\,dx\). The tube condition and the Riccati test are invariant under a simultaneous translation of the reference fields and their test functions. The translated witness is used slice by slice; its time derivative never enters that test.

At fixed registered material label, the first variations are
\[
 \delta\log r_0=-\langle kZ\rangle_x,\quad
 \delta v=v\,\delta\log r_0+r_0^{-1}(Z_{xx}+v^2 Z),\quad
 \delta w=2w\,\delta\log r_0+r_0^{-1}(Z_{xxx}+3vwZ+v^2 Z_x).
\]
The last identity follows by applying the pure-normal commutator to \(r_0^2\partial_l k\). Define the normalized position of a material label by \(x=r_0^{-1}\int_{u_*}^u dl\) in the family registered at the endpoint, keeping one material anchor \(u_*\). Differentiating and applying Cauchy–Schwarz on one period gives
\[
 |\delta x|\le 4\pi\,r_0^{-1}\|v\|_{L^2(dx/(2\pi))}\|Z\|_{L^2(dx/(2\pi))}.
\]
It holds simultaneously for all labels. After the family integral this phase drift multiplies the uniform norms of the *reference* \(v_x\) or \(w_x\) to compare fields at equal arclength angles. No time derivative of the fitted spatial translation is needed. These formulas account for each of the terms in the curvature and curvature-gradient recovery used by the corrected tube checker.

For the \(j=w_x\) estimate, the true angular equation reads \(\theta_\tau=-\theta_{xxxx}+N\), \(N=-\tfrac32v^2w+vU\). Differentiate three times in the Duhamel formula. A comparison member of age at least \(\delta/r^4\) can be restarted that far in its own natural clock: place the three derivatives of the old reference on that reference and place just one derivative of the heat kernel on the \(w\) difference. For a younger member one uses the actual corrected launch \(j\), including the reference-change allowance. The nonlinear term uses \(\int_0^\delta (\delta-s)^{-3/4}\,ds=4\delta^{1/4}\); this explains the factor in the smoothing code. The age and all parabolic windows are measured in the individual member's clock. An \(L^2\)-initial Jacobi field needs only derivatives through order three because the largest \(L^2\to L^\infty\) time singularity has exponent \(7/8<1\).

For a tube declared on successive half-open subslabs, its bounds can jump at a shared endpoint. To establish the new box at the common time, start at launch parameter \(\sigma=\xi\), where the corrected reference is strictly inside, and continue backwards in \(\sigma\). At an alleged first exit all positive-duration histories lie in the preceding certified time slabs. The terminal-time variation formulas only require the candidate new bounds for intervening launch parameters up to that alleged exit. All positive integration estimates in the program bound such a truncated family by the full nonnegative integrals. Strict recovery excludes the exit. Compactness and continuity, allowing a common spatial translation modulo \(2\pi\), then provide the usual continuation within the new slab.

The time-smoothing constants can be checked in the periodic Fourier normalization. With \(a_m=(2m+1)/8\), the \(L^2(dx/(2\pi))\) to \(L^\infty\) kernel norm is the square root of \(\sum_{k\in\mathbb Z}|k|^{2m}e^{-2u k^4}\), with \(k^0=1\) for \(m=0\). Comparing positive integer samples of the unimodal function \(z^{2m}e^{-2z^4}\) with its integral plus its maximum gives the stated \(H_m u^{-a_m}\) for \(0<u\le1\). The real-line \(L^1\) kernel estimate uses Cauchy–Schwarz with \((1+x^2)^{-1}\), then Parseval for the multiplier and its derivative. Periodization preserves the \(L^1\) upper bound. The multiplier estimate \(\sup_k |k|^2e^{-u k^4}\le(2e)^{-1/2}u^{-1/2}<0.43u^{-1/2}\) is used in \(L^2\).

In a fixed window take a common energy envelope \(G\) bounding the normalized \(L^2\) solution throughout. Measure curvature powers in the row's frequency unit \(r\), put \(r^4u\le d\), and let \(P,B,Q\) bound the absolute lower-order coefficients in the corresponding powers \(r^2,r^3,r^4\). With \(\|Z_{xx}(u)\|_2\le C_2 u^{-1/2}G\), Fourier interpolation gives \(\|Z_x(u)\|_2\le (1+C_2)u^{-1/4}G/2\). Applying Duhamel and taking the supremum of \(u^{1/2}\|Z_{xx}(u)\|_2/G\) gives, for \(a_2=0.43\),
\[
 T_1=a_2P\pi\sqrt d,\qquad T_2=(a_2B/2)\operatorname{B}(1/2,3/4)d^{3/4},\qquad
 C_2=\frac{a_2+T_2+2a_2 Qd}{1-T_1-T_2}.
\]
Substitution in the \(H_m\) convolution gives
\[
 C_m=H_m\!\left[1+P C_2\operatorname{B}(1/2,1-a_m)\sqrt d+
    (B/2)(1+C_2)\operatorname{B}(3/4,1-a_m)d^{3/4}+Qd/(1-a_m)\right].
\]
For old launches take the short window ending at the target; for younger launches take their entire age. The envelope \(G\) is obtained by first taking the physical \(L^2(dl/(2\pi))\) gain from the launch to the target and then using the minimum radius of the smoothing window. Integration over younger launch parameters against \((\xi-\sigma)^{-a_m}\) uses the physical-to-natural clock ratio, including its lower bound \(0.99\).

The projected reference is continuous and piecewise smooth at the joins. To use the mass-to-separation theorem, reverse the endpoint family: it starts from the reference at \(\sigma=\xi\) and ends at the true flow at \(\sigma=0\). Compose its parameter on each closed subinterval with a smooth increasing reparametrization flat to all orders at both ends. The resulting path is globally smooth, with all path derivatives zero at each join; it may be extended constantly before and after its ends. Normal registration in this parameter then gives the smooth normal deformation required by the formal mass-to-separation theorem. Its metric length is invariant under these reparametrizations.

## Numerical endpoint checks and scope

The accompanying independent script reads the two initial dyadic coefficient layers as exact rational numbers, checks the seed's sine/cosine root-center corrections directly, and finds \(8\eta<2.460644\,10^{-32}\) including both certified root errors. Only modes \(1\) and \(24\) have nonzero center-rounding errors. Initializing the actual solution at \(X(0)\) gives zero initial Jacobi cost; if the initial height is taken from the exact seed, its change in the closed lift is at most \(16\eta\) for initial radius eight and a fixed common center.

The terminal whole-subslab bound alone gives a physical curvature ceiling about \(0.717\). At the endpoint itself the script uses Arb on 4096 equally spaced points of the final high angular polynomial and fills the grid by its exact Wiener derivative bound. It gives \(\sup |\theta_x|<6.392\); adding the old-reference metric error and the recovered tube radius gives physical curvature below \(0.697\) for **every** member of the endpoint comparison family, subject to the full tube conditions. The formal threshold \(0.71\) can therefore be used. If the numerical final path length is in \(L^2(dl/(2\pi))\), the geometric theorem uses \(\sqrt{2\pi}\) times that value.

The remaining numerical obligations are matching initial and terminal reference height bounds after the corrections, strict recovery on all 454 subslabs, the physical terminal path-length check, and consistent hashes of the reference layers and bounds used throughout. Neither a simulated sign of the height gap nor a prefix establishes those facts for the whole trajectory. [Independent exact-rational and Arb check](reference_checks.py) · [Check output](reference_checks.json)
