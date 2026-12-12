# Explicit complex width of the elliptic return estimate

In [MirrorDefect.md](MirrorDefect.md) one can take **any**
$$
              0<\rho<\rho_*=\operatorname{atanh}(t_*)-
                                             \frac{t_*}{1+t_*^2}
$$
in all the exponential bounds, with constants and lower thresholds on $m$ depending on the chosen width. In particular, if there is an additional shape along a subsequence then along it
$$
        \limsup_{m\to\infty}\frac1m\log |d_{1,m}|\le -4\rho_*
$$
for the first sine coefficient of the scalar error, with $\log0=-\infty$. This is an upper bound only.

## The inverse angle

At fixed real $0<t<1$ write $\eta=(1-t^2)/(1+t^2)$ and $v_*=\operatorname{atanh}t$. The holomorphic map
$$
                        \alpha(\xi)=\xi+\eta\sin(2\xi)/2
$$
has derivative of positive real part on $|\operatorname{Im}\xi|<v_*$, since $\eta\cosh(2v_*)=1$. In particular it is univalent there, by integrating the derivative along line segments. For $0<v<v_*$ the image of the horizontal line $\operatorname{Im}\xi=v$ lies at imaginary height at least
$$
                      v-\tfrac12\eta\sinh(2v),
$$
and the negative line satisfies the opposite bound. The function on the right increases to $v_*-t/(1+t^2)$, which is therefore positive. Every point between these two bounds has a preimage in $|\operatorname{Im}\xi|<v$. For example, continuously replace $\eta$ by $r\eta$, $0\le r\le1$, starting with the identity. A preimage stays in the strip by the boundary estimates, stays bounded because the sine perturbation is bounded in the strip, and continues by nonvanishing of the derivative. This proves that the inverse exists holomorphically throughout the indicated image strip.

The upper critical point $\xi_*=\pi/2+i v_*$ maps to $\pi/2+i(v_*-t/(1+t^2))$. The derivative vanishes simply there and the inverse has a square-root branch point, approached along the vertical through $\pi/2$. The lower point is the complex conjugate. These are genuine singularities of the **limiting inverse angle**. This does not identify singularities of the exact functions $\lambda_m,\beta_m$.

## Continuation of the return construction

Fix $\rho<\rho'<\rho''<\rho_*$ with $\rho>0$. At the limiting parameters (8) of [MirrorDefect.md](MirrorDefect.md) the entire averaged trajectory for $|\operatorname{Im}s|\le\rho''$ is obtained by taking $\alpha=s+n\pi h$, $0\le h\le1$. Its complexified values lie in a compact family modulo $\pi$, with $\xi$ in a closed substrip of $|\operatorname{Im}\xi|<v_*$. In particular
$$
          w=B^2(\cos^2\xi+t_*^2\sin^2\xi)
            =\tfrac12 E_*\partial_\xi\alpha
$$
has positive real part bounded below. Both $\Pi$ and the independent complexification of its conjugate are nonzero. Thus all expressions in (3)–(5) of that paper are holomorphic there. The two complexifications of $\mathcal E$ and its conjugate also stay nonzero since their product is $c^2 B^4(1-t_*^2)^2$. For clarity the angle correction in the complexified coordinates is
$$
   \vartheta-\theta=\frac1{4i}\left[
       \log(\mathcal E_c/\mathcal E)-
       \log(\mathcal E_c^-/\mathcal E^-)\right],
$$
where the minus superscript denotes continuation of the conjugate and both logarithms use the branch near one. Thus one need not choose a global argument in the ambient complex space. The real scalars $E,J$ continue by their polynomial formulas, and the inverse from $E,J$ to $B,t$ is regular at the limiting pair. The inverse angle at nearby parameters exists on a neighbourhood of the same compact trajectory by the implicit function theorem and uniqueness of the local continuations.

One can therefore perform the uniform averaging and the implicit construction on $|\operatorname{Im}s|\le\rho'$ with a fixed small complex neighbourhood of the limiting unknowns. In detail, use the coordinates $\alpha,e,j,\vartheta$ there as a small analytic perturbation of the uncorrected coordinates. The local state inversions needed at the sections are uniformly nonsingular by the preceding compactness, and the continuous evolution may be computed in the original coordinates with the lifted angles followed along it. The limiting Jacobian in (7) is nonsingular also at complex $s$ in this strip. Its first two equations are unchanged and (9) on the fixed-size slice follows there by analytic continuation in $s$, with the same transverse derivatives. All error estimates in Section 2 of that paper use uniform bounds on fixed complex neighbourhoods of these trajectories, which are now available. The contraction construction gives the same real root on the real axis by local uniqueness. Translation of the Fourier integrals to height $\rho$ proves the stated rates, including for the three geometric integrals. For other observables the same width requires holomorphy and uniform bounds near this larger family.
