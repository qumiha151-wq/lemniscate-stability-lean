# Testing whole-curve migration using a normal deformation

Let $H$ bound the maximum height of the initial curve. To prove migration it suffices to show that the minimum height of a later curve exceeds $H$. For the candidate studied here, a bound on the length of a deformation of the terminal curves would establish that strict inequality. The full-evolution bound for the genuine flow remains open.

## A test on a terminal curve

Choose a clearance $g>0$ and a curvature bound $K>0$. Write $c=K/2$ and define

$$
f(d)=\frac{d_+}{1+c d_+},\qquad
M(\gamma)=\int_\gamma f(H+g-y)^2\,ds .
$$

The measure is physical, unnormalized arclength. A curve above $H+g$ has zero mass. For a smooth deformation of closed curves of curvature at most $K$ in absolute value and scalar normal speed $V$, the variations of height and arclength give

$$
\left|\frac{dM}{d\epsilon}\right|
\leq 2\sqrt M\left(\int_\gamma V^2\,ds\right)^{1/2}.
$$

Indeed, for $d>0$, $f'(d)+c f(d)\leq1$. The square $f^2$ has a continuous derivative at zero. The tangential contribution to the integral is a periodic total derivative. Regularizing the square root by $\sqrt{M+\eta^2}$ and letting $\eta$ tend to zero shows that any deformation starting above $H+g$ satisfies

$$
\sqrt{M(\gamma_{\mathrm{end}})}
\leq \int \left(\int_{\gamma_\epsilon} V^2\,ds\right)^{1/2}d\epsilon .
$$

Both sides are invariant under spatial reparametrization. At a minimum of height on a unit-speed closed immersion, $y'=0$ and $|y''|\le K$. If the minimum is at most $H$, then $y(s)\le H+Ks^2/2$ on the adjacent arcs, with the minimizing point at $s=0$. Choose $r$ so that $2r$ is at most the period and $Kr^2/2\le g$. On $[-r,r]$,

$$
f(H+g-y(s))\ge \frac{g-Ks^2/2}{1+Kg/2}.
$$

Integrating its square gives

$$
M(\gamma_{\mathrm{end}})\ge
\frac{2(g^2r-gKr^3/3+K^2r^5/20)}{(1+Kg/2)^2}.
$$

With $g=0.0108$, $K=0.71$, and $r=0.17$, the square root of this lower bound exceeds **0.00464**. A deformation of normal length at most **0.00455** would therefore prove strict migration if the curvature bound holds along the deformation. The estimate applies to immersed curves with self-intersections. The complete Lean theorem starts with smooth immersed curves in material coordinates, constructs the arclength chart, and deduces sufficient arclength from $EL\ge 2\pi^2$ and the curvature bound. It produces one strict line for the two slices. The shape derivative and its integrated bound are proved for an arbitrary smooth deformation in normal gauge. [Physical two-slice theorem](../../Migration/GeometryTerminalLine.lean) · [Normal variation](../../Migration/NormalPathVariation.lean) · [Terminal contact estimate](../../Migration/NormalPathHeight.lean)

## Comparing the two reference curves

The first reference uses the published Chebyshev angular path with its integrated vertical center and scale. The second uses the stitched Radau path. If $m$ and $C$ are the minimum and center of the first curve, the loss on transferring its minimum to the second is at most

$$
|\Delta C| +(e^{|\Delta\log\rho|}-1)|m-C|
+2\rho_{\rm new}\|\theta_{\rm new}-\theta_{\rm old}\|_2 .
$$

This follows from monotonicity under positive spatial scaling and the norm of the mean-zero periodic primitive from normalized spatial $L^2$ to $L^\infty$, which is at most two. The scale term uses the distance of the old minimum from its center. [Published enclosure of the first minimum](IntegratedHeight.md)

Applying the stored full-path scalar comparison to the terminal section gives a lower bound **0.01083673** for the clearance of the second reference. Its Fourier coefficients give $\|\theta_x\|_\infty<6.39144$. The closed curve has derivative $\rho(e^{i\theta}-\langle e^{i\theta}\rangle)$, hence $|k|\le\|\theta_x\|_\infty/[\rho(1-|\langle e^{i\theta}\rangle|)^2]<0.695218$. This curvature estimate applies to the reference itself.

Run `python check_section.py` with python-flint to verify the terminal calculation with Arb intervals. The file `terminal_section.json` contains the exact terminal dyadic coefficients, the input bounds, and hashes identifying the full-path evidence. The short verifier checks the terminal curvature on 4096 nodes with a global second-derivative remainder. It takes the cumulative center, scale, closure, and angular comparison bounds as inputs. The initial center comparison used the older polynomial log radius in its velocity integral. Its error relative to the continuously integrated log radius is at most $4.402\times10^{-9}$. We multiply the entire nonnegative cumulative center-error bound by $\exp(4.402\times10^{-9})$ to include this scale uncertainty. The input file identifies the frozen Radau archive by SHA-256.

The estimate of the propagated **source** is below $0.001695$ with measure $ds/(2\pi)$, or **0.004249** with measure $ds$. To apply the criterion, one still needs to bound the genuine terminal deformation by that propagated source, including control of the intermediate solutions used in the evolution estimate.

One ingredient in that evolution estimate is the normal Jacobi quadratic form. Periodic integration by parts rewrites it using only $k$ and $k_s$ as coefficients. The reduced form and an explicit comparison with a reference on a curvature and curvature-gradient neighborhood have separate Lean proofs. [Reduced Jacobi form](../../Migration/NormalJacobiTwoDerivatives.lean)

## A time-window alternative

One can also use the unbounded squared deficit $(H+g-y)_+^2$. In a coordinate of period $P$, suppose the genuine heights have Lipschitz constant at most $B>0$ and $2g/B\le P$. Any point at or below $H$ forces a spatial deficit integral of at least $2g^3/(3B)$, by integration on its two sides. If the time-averaged integral over a later window is strictly smaller, one time in that window has a strictly separated curve. The squared difference from any matched reference height above $H+g$ dominates the deficit pointwise. This comparison uses positions and a speed bound for the true curve. [Lean proof of the time-window criterion](../../Migration/HeightDeficitWindow.lean)
