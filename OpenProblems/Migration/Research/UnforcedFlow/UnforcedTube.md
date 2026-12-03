# Transport of the closed reference defect by unforced elastic flows

This argument gives a finite test for propagating an actual-flow error bound across an arbitrary number of the stated normalized time intervals. The output records the intervals for which the numerical inputs pass. A terminal conclusion requires every interval through the claimed terminal time.

## The comparison family

Use the normalized measure \(dx/(2\pi)\) for functions of the uniform arclength coordinate \(x\) and the physical measure \(ds/(2\pi)\) on a curve. For a closed reference \(Y\) at physical time \(t\), let \(F(t,s)\) be the free elastic flow at \(t\) started at \(Y(s)\) at time \(s\le t\). These unforced flows exist for every smooth regular closed initial curve. For a reference with finitely many smooth time pieces use each piece separately. The variation in the starting time satisfies the homogeneous normal Jacobi equation with normal initial data equal to the reference normal velocity defect. Indeed, differentiating \(\Phi_{t-s}(Y(s))\) gives the derivative of the autonomous flow applied to \(Y'(s)-G(Y(s))\), where \(G\) is its evolution vector field. A tangential part of this initial variation is transported by reparametrization and has zero normal component. The physical derivative is taken before each individual unforced orbit is expressed using its natural time.

Write \(R\) for the angular defect, \(T=e^{i\theta}\), \(N=iT\), \(g=\langle T\rangle\), \(H=w^2-v^4/2\), \(U=DH-vw\), with \(v=\theta_x,w=\theta_{xx}\). The closed reference is \(Y=C+\rho DT\) with \((\log\rho)'=-\langle H\rangle\), \(C'=\rho\langle UT\rangle\) and \(dt/d\tau=\rho^4\). A prime here denotes its specified normalized time. For \(f=-\theta_{xxx}-v^3/2\), differentiation yields

\[
 (\rho T)'=\rho\{\partial_x(fN+UT)+NR\},\qquad
 Y'=\rho\{fN+UT+D(NR)\}.
\]

The mean of \(fN\) vanishes by periodic integration. In particular \((\rho g)'=\rho\langle NR\rangle\). The primitive takes normalized \(L^1\) to \(L^2\) with norm at most \(\pi/\sqrt3<2\) by its Fourier multipliers, and to \(L^\infty\) with norm at most \(\pi\) by its sawtooth kernel. For a residual band of frequencies \(|k|\ge m>0\), writing \(B=DR_m,C=D^2R_m\) and integrating twice gives

\[
 \begin{split}
 \|D(NR_m)\|_2&\le[m^{-1}+(\|v\|_\infty+2\|N_{xx}\|_2)m^{-2}]\|R_m\|_2,\\
 |\langle NR_m\rangle|&\le \|N_{xx}\|_2 m^{-2}\|R_m\|_2.
 \end{split}
\]

Here \(D(NR_m)=NB-\langle NB\rangle-D(N_x B)\); apply the same identity to \(N_x B\). The bound \(\|N_{xx}\|_2\le\|w\|_2+\|v\|_\infty\|v\|_2\) applies throughout each slab. The trivial norm-one bounds are also available. Each band is a Hilbert-valued polynomial of time degree at most \(5p\). Its time supremum norm on a slab of length \(h\) is at most \((5p+1)\) times its RMS norm: expand in shifted orthonormal Legendre polynomials on the unit interval and use \(\sum_{j=0}^{5p}(2j+1)=(5p+1)^2\). An additive, spatial \(L^2\) quadrature error for the whole residual contributes only once to either integrated norm. For the corresponding time supremum one can apply the Legendre evaluation bound to the quadrature errors in the full Hilbert space, as described below.

To see the latter assertion directly, project all sampled residual values and sample errors onto time polynomials of degree \(5p\) by positive Gauss quadrature. Evaluation at any time uses the degree-\(5p\) reproducing kernel. Its discrete weighted squared norm is its continuous one by quadrature exactness. It follows by Cauchy–Schwarz that an additive weighted \(L^2\) error of size \(e\) contributes at most \((5p+1)e\) to the time-uniform error of the assembled full spectral vector. Independently projecting each disjoint band gives the same pointwise band upper bounds computed from the sampled band norms. The spatial factors \(N,N_{xx}\) can vary in time as their bounds hold uniformly.

In the true arclength metric of \(Y\), the normal defect has an additional correction from \(Y_x=\rho(T-g)\). With \(b=1-g\cdot T\) and \(a=|T-g|\), its tangent is \((T-g)/a\), its curvature is \(vb/(\rho a^3)\) and its arclength derivative is \((\rho a)^{-1}\partial_x\). When \(|g|\le0.01\), substituting these quantities in \(k_{ss}+k^3/2\) bounds the pointwise additional defect divided by \(\rho\) by

\[
 |g|[7|\theta_{xxx}|+16|vw|+12|v|^3+1.02|U|].
\]

The rational scalar majorants are calculated in normal_budget.py. The forcing in physical \(L^2(ds/(2\pi))\) per unit reference \(\tau\) gains the factor \(\rho\sqrt{\rho(1+|g|)}\). Integrating the mean-tangent residual from the accurately initialized first slice controls \(g\) itself. The initial curve in the existence test may be this exactly closed \(Y(0)\).

## Curvature tube and native time

The auxiliary path and each restarted solution are compared at a fixed physical time, with each curve expressed in its own uniform arclength coordinate, allowing a rotation of the origin. Put \(\bar\rho=L/(2\pi)\) for the physical curve and let \(r\) be the slab-specific Riccati root. The two curvature components to control are \(v/r=\bar\rho k/r\) and \(w/r^2=\bar\rho^2 k_s/r^2\). In the normalized Hessian the term \(-7vv_{xx}Z^2/2\) can be integrated by parts. The full lower order terms in coordinates scaled by \(r\) become

\[
 \tfrac52 v^2 Z_x^2+(\tfrac12 w^2-\tfrac54v^4)Z^2+7vwZZ_x,
\]

where in this display all spatial quantities are dimensionless in the Riccati length scale. This identity only modifies the comparison of quadratic forms; the known reference Riccati square completion still supplies its upper rate \(r^4/\bar\rho^4\) in physical time. The perturbation cost is the larger diagonal perturbation plus the absolute off-diagonal perturbation, as computed in curvature_caps.py.

Assume initially that the length log ratio of a trial to the corrected closed reference is less than 0.001 and both curvature components are in their stated boxes around the older physical reference. Since \(\bar\rho_Y=\rho\langle|T-g|\rangle\), with \(|g|<10^{-9}\), the native natural time \(d\sigma=dt/\bar\rho^4\) of each trial has speed between 0.99 and 1.005 relative to reference \(\tau\). The physical \(L^2\) norm of the Jacobi field grows from its source at most by \(\exp[1.005\int r^4\,d\tau]\) up to the time under consideration. This norm already contains the evolving physical measure.

## Homogeneous third-derivative smoothing

All functions below are on the trial's own uniform period \(2\pi\). Its normalized angle satisfies

\[
 \theta_\sigma=-\theta_{xxxx}+N_0,\qquad N_0=-\tfrac32v^2w+vU.
\]

The tangential gauge has mean-zero tangential speed \(U= D(w^2-v^4/2)-vw\). Bounds for \(V=\|v\|_\infty/r, W=\|w\|_\infty/r^2, \|U\|_\infty/r^3, \|N_0\|_\infty/r^4\) follow from the assumed two-component tube. curvature_caps.py bounds the Fourier fields at the time-polynomial center, uses spatial Bernstein bounds for the continuous maxima, and adds the remaining Chebyshev modes. The uniform-arclength metric conversion, the allocated curvature tube and the time-polynomial variation enter the bound on \(U\) through \(\pi\|\Delta H\|_1\).

For \(S_t=\exp(-t\partial_x^4)\) let \(H_j\) satisfy \(\|\partial_x^j S_t\|_{\infty\to\infty}\le H_j t^{-j/4}\). Periodizing the real-line heat kernel gives the same bound as on the line. Writing \(f(\xi)=(i\xi)^j e^{-\xi^4}\), weighted Cauchy–Schwarz and Parseval give \(H_j^2\le(\|f\|_2^2+\|f'\|_2^2)/2\), and jacobi_smoothing.py uses the positive square root of that explicit admissible upper bound. A short native window \(a=10^{-6}/r^4\) bounds \(j=\|\theta_{xxx}\|_\infty/r^3\). If the restarted solution is at least \(a\) old, apply \(\partial_xS_a\) to its \(w\) at the back of the window. Split this into the known older reference \(w\) and the small tube deviation, absorbing the former with \(H_0\|\partial_x w_*\|_\infty\) and the latter with \(H_1 a^{-1/4}\|w-w_*\|_\infty\). The phase of the reference can be chosen at that one time. The Duhamel term is at most \(4H_3 a^{1/4}\sup\|N_0\|_\infty\). At smaller age use the spatial third derivative of the corrected launch curve directly, with its measured difference below \(10^{-5}r^3\). All precursor slabs intersecting these short native windows are included using the time-speed lower bound.

The Jacobi field of a variation taken at fixed physical time then obeys, in the native coordinates along that individual unforced solution,

\[
 Z_\sigma=-Z_{xxxx}-p Z_{xx}+bZ_x-qZ,\quad
 p=5v^2/2,\quad b=U-5vw,\quad q=3w^2+4v\theta_{xxx}+3v^4/2.
\]

These expressions follow by differentiating the normal velocity in the pure normal material gauge and then adding the equiarclength tangential velocity. Write \(P,B,Q\) for uniform upper bounds on the absolute values of these three coefficients on the native window (with their dimensional powers of \(r\) restored in the next formulas). For a window of length \(d\), let \(M=\sup\|Z\|_2\) there and measure elapsed time \(u\) from its left endpoint. Set \(J=\sup_{0<u\le d} u^{1/2}\|Z_{xx}(u)\|_2/M\). The bound \(\|\partial_{xx}S_t\|_{2\to2}\le0.43t^{-1/2}\) follows by maximizing the Fourier multiplier. Interpolation gives \(\|Z_x(u)\|_2\le(1+J)M/(2u^{1/4})\). The Duhamel formula therefore yields

\[
 J\le0.43\{1+P\pi d^{1/2}J+(B/2)\mathrm B(1/2,3/4)d^{3/4}(1+J)+2Qd\}.
\]

The computed coefficient of \(J\) on the right is strictly less than 0.8. For \(n=0,1,2,3\), set \(a_n=(2n+1)/8\). Fourier Cauchy–Schwarz gives \(\|\partial_x^nS_t\|_{2\to\infty}\le h_n t^{-a_n}\) for \(0<t\le1\): bound each of the two one-sided sums of \(k^{2n}e^{-2tk^4}\) by the continuous integral plus the largest summand. A second application of the Duhamel formula gives

\[
 \|\partial_x^nZ(d)\|_\infty \le C_n d^{-a_n}M,\quad
 C_n=h_n[1+P J\mathrm B(1/2,1-a_n)d^{1/2}
 +(B/2)(1+J)\mathrm B(3/4,1-a_n)d^{3/4}+Qd/(1-a_n)].
\]

The computation uses \(d\) no larger than \(0.001/r^4\) or the native age of the source. The dimensionless coefficients are converted into the scale of each target slab including its precursor slabs. In the most singular case \(a_3=7/8<1\). For a source slab of width \(h\) at distance at least \(D\) from the target, its contribution from the singular factor is bounded using its uniform-in-time force times \(0.99^{-a_n}\min\{h^{1-a_n}/(1-a_n),hD^{-a_n}\}\); omit the second bound at \(D=0\). The older sources use their integrated force and the fixed window. unforced_tube.py uses exact rational interval widths and applies the more conservative sum of the two bounds in the overlapping recent region.

## Return to the two curvature components

At fixed target time choose horizontal parameters along the path of restarted solutions, removing the tangential variation by integrating its scalar reparametrization equation in the starting-time variable. For piecewise smooth paths this is done on each consecutive piece. A pointwise normal variation \(Z\) has

\[
 \delta ds=-kZ\,ds,\quad
 \delta k=Z_{ss}+k^2Z,\quad
 \delta k_s=Z_{sss}+3kk_sZ+k^2 Z_s.
\]

Let \(P_n\) be the integral of \(\|\partial_x^nZ\|_\infty\) along the starting-time path, and \(L_2\) the integral of its normalized \(L^2(dx/(2\pi))\) norm. The total variation of log length is at most \(l=\sup(\|v\|_2/\bar\rho)L_2\). A horizontal label's uniform arclength coordinate measured from a common horizontal basepoint changes by at most \(4\pi l\). This follows by differentiating \(x=\bar\rho^{-1}\int_0^u ds\) and bounding both terms by Cauchy–Schwarz. Thus the curvature and curvature-gradient deviations from the corrected reference in a common uniform coordinate are at most

\[
 \begin{split}
 &V l+\bar\rho_{\min}^{-1}[P_2+(Vr)^2P_0]/r
     +4\pi W_*r l,\\
 &2W l+\bar\rho_{\min}^{-1}[P_3+3VW r^3P_0+(Vr)^2P_1]/r^2
     +4\pi J_*r l .
 \end{split}
\]

Here \(W_*,J_*\) bound the normalized first and second curvature derivatives of the corrected reference; they come from the measured perturbation of the old reference fields. These are the spatial Lipschitz constants needed to change back from horizontal labels. Adding the independently checked displacement of the corrected reference from the older Riccati tube gives the two tested upper bounds.

Every suffix of the comparison path from a restarted flow to the reference satisfies the same upper bounds as the full path, since all source bounds are nonnegative. At the initial vertex the corrected reference belongs strictly to the tube. Continuous dependence on data for the unforced flow and compactness of the phase circle allow the usual first-exit argument inside each slab.

At the left endpoint of a new slab its admissible component boxes may shrink. At that physical time, start with the launch at the endpoint itself, whose terminal slice is the corrected reference. Move backward in the launch parameter until a possible first exit from the new boxes. All strictly earlier physical times are already covered using the preceding slabs. At the interface time the suffix from the putative exit to the reference lies in the new boxes. The bounds for the whole nonnegative source integral dominate this suffix and place its left end strictly inside the new boxes. This rules out an interface exit. Compactness of the launch interval then gives the ordinary continuation argument inside the new slab. The length test simultaneously justifies the native-time comparisons. A piecewise smooth terminal variation can be integrated a piece at a time for the uniform position bound, or joined after smooth monotone time changes flat at each joining endpoint when a smooth-parameter comparison theorem is required.
