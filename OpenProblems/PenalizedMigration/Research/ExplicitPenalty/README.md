# An explicit migrating example for the positive length penalty

Let the energy be $E_\mu=\frac12\int k^2\,ds+\mu L$. The exact immersed curve from the free-flow certificate, with its rotation through $\pi$ and translation by $9/40$, migrates for every $0\le\mu\le2^{-66}$. In the coordinates before the rigid motion its initial maximum is at most $0.221498412084000001$ and its true terminal minimum is at least $0.232335132082419925$. The same reference observation time lies in $[23.337304763904345168,23.798217297168895612]$. For any prescribed $\lambda>0$, multiply this initial immersion by the explicit positive factor $2^{-33}/\sqrt\lambda$. The observation time is multiplied by $2^{-132}/\lambda^2$. This follows from the similarity law in the parent project. [Exact initial curve](../../../Migration/Research/UnforcedFlow/InitialCurve.md) · [Penalty scaling](../../PenalizedMigration.lean)

## Reference and differential equations

Use the free-flow reference $Y=C+\rho D(e^{i\theta})$ and its unchanged clock $dt/d\tau=\rho^4$. At a fixed physical target time $t$, compare $Y(t)$ to the actual penalized flow by restarting the **penalized** flow from each $Y(s)$, $0\le s\le t$. The normal component of the derivative in $s$ is a homogeneous Jacobi field along each restarted penalized solution. Its initial data are the reference normal defect for the penalized equation. This is the same differentiation of the autonomous solution operator as in the free comparison. The geometric variation formulas for length, curvature and curvature gradient, the removal of tangential variation at a fixed physical time, and the continuation across slab interfaces are unchanged. [Free comparison proof](../../../Migration/Research/UnforcedFlow/UnforcedTube.md)

Write $R=L/(2\pi)$ for a restarted smooth curve's own radius, $x$ for its uniform period-$2\pi$ arclength coordinate, $d\sigma=dt/R^4$, $v=Rk$ and $w=v_x$. The scaled normal velocity $f=-v_{xx}-v^3/2+\mu R^2v$ and the mean-zero tangential speed $U$ satisfy $U_x=v f-\langle vf\rangle$. Consequently

$$U_\mu=U_0+\mu R^2D(v^2),\qquad
\theta_\sigma=-\theta_{xxxx}-\tfrac32v^2w+vU_0+\mu R^2w+v(U_\mu-U_0).$$

The physical normal Jacobi equation gains $\mu(Z_{ss}+k^2Z)$ by the first variation of curvature. In uniform arclength coordinates the three terms in $Z_\sigma=-Z_{xxxx}-pZ_{xx}+bZ_x-qZ$ are therefore

$$p=\tfrac52v^2-\mu R^2,\qquad b=U_\mu-5vw,\qquad q=3w^2+4v v_{xx}+\tfrac32v^4-\mu R^2v^2.$$

The evolving physical measure also contributes to the quadratic estimate. The increment of $\tfrac12\partial_t\int Z^2\,ds$ is $\mu[-\int Z_s^2\,ds+\tfrac12\int k^2Z^2\,ds]$. The negative first term may be discarded. These formulas include all penalty terms in the physical growth and the native smoothing estimates.

## Rational comparison with the frozen tube

For a slab with Riccati scale $r$, the existing tube gives $|v|\le rV_0$, $|w|\le r^2W_0$, $|U_0|\le r^3U_{0,*}$ and $|{-\tfrac32v^2w+vU_0}|\le r^4N_{0,*}$. There is no equation assumption on an instantaneous shape in these bounds beyond membership in its two curvature boxes. If $\rho_-,\rho_+$ bound the ideal reference radius on the slab, the bootstrap gives $R<\frac{1002}{1000}\rho_+$. Indeed the log length ratio is below $1/1000$ and the tangent closure error is below $10^{-9}$. The lower bound on the native speed remains $0.99$. Its upper bound in reference time is

$$\frac{d\sigma}{d\tau}\le(1-10^{-9})^{-4}e^{4/1000}
    \le(1-10^{-9})^{-4}(1-4/1000)^{-1}.$$

The extra native energy rate, divided by $r^4$, is at most $\mu R^2 V_0^2/(2r^2)$. For each row the checker multiplies one plus this allowance by the displayed upper clock bound. The product is strictly below $1.005$, so all original exponential growth factors apply also to the penalized variations.

The primitive has $\|D\|_{L^1(dx/(2\pi))\to L^\infty}\le\pi<4$. On each slab the added tangential and angular terms have physical dimensionless magnitudes bounded respectively by

$$A=4\mu R_{\rm high}^2(rV_0)^2,\qquad B=\mu R_{\rm high}^2 r^2 W_0+(rV_0)A.$$

For each target window the checker takes maxima over every predecessor slab used in the original smoothing estimate. It verifies that $r^3U_{0,*}+A$ and $r^4N_{0,*}+B$ fit the original recorded window bounds for $U$ and the nonlinear angular right-hand side, after conversion to the target $r$. Thus the bound $J$ for $|v_{xx}|/r^3$ still holds for short and long ages. Denote the original window bounds for the scaled $v,w,U_\mu$ by $V,W,U$. With $c=\mu\max_{\rm window}R_{\rm high}^2/r^2$, it separately checks that $5 V^2/2+c$, $U+5VW$ and $3W^2+4VJ+3V^4/2+cV^2$ lie below the stored upper bounds for $|p|/r^2$, $|b|/r^3$ and $|q|/r^4$. Hence all original positive heat and smoothing majorants remain applicable.

The new launch forcing per unit $\tau$ has norm at most $\mu\rho_+^4 rV_0/\sqrt{R_Y}$ in $L^2(ds/(2\pi))$, since $R_Y=L[Y]/(2\pi)$ and $R_Y k_Y$ obeys the same curvature bound. Every $R_Y$ exceeds one, as independently checked from $\rho_-(1-10^{-9})$. Put $S=\mu\rho_+^4 rV_0$. With $h$ the slab width, $hS$ and $S$ add at most $0.515731$ times the original integrated and time-uniform source allowances, respectively. Doubling both original allowances bounds the full penalized defect.

With the same exponential rates, kernel constants and windows, the propagated Jacobi norms and their time integrals depend positively and linearly on these two source allowances. The recovered curvature and length upper bounds also contain nonnegative source-independent terms. Doubling the three recorded free-flow ratios therefore bounds the three ratios of the penalized family. Their maxima are below $0.002509$, $0.004787$ and $0.000000404$. This is strict for every subinterval and every suffix of its launch family, as required by the interface and first-exit argument in the free comparison. The final physical position error is at most twice the free error, or $0.000000013882018898$. The resulting true height separation is at least $0.010836719998419924$. All estimates are monotone in $\mu$ on $[0,2^{-66}]$.

## Reproduction

The first checker uses Python's `Fraction` class. It decodes the original binary64 bounds exactly and evaluates every new comparison over the rationals. All 454 selected rows fit in the two authenticated transcript parts. An independent rational implementation reads the eight original tables, constructs the exact subinterval widths and rational Riccati scales, and encloses both the printed decimals and their binary64 values. It bounds the added source by $0.515730833051709739$ times the original allowance, so a common multiplier $8/5$ suffices. It obtains the stronger true terminal lower height $0.232335134858823704$ and true height separation $0.010836722774823703$. Both calculations use the original geometric estimates, window definitions and free-flow source enclosures. [Rational checker](explicit_penalty.py) · [Selected values and five input hashes](explicit_penalty_result.json) · [Archived table index](table-index.json) · [Independent implementation](independent_recheck.py) · [Independent output and eight input hashes](independent_result.json)

```sh
python explicit_penalty.py --table table-index.json
```

To reconstruct the selected table from the original archive, replace `FROZEN` by its directory and run the following command. The resulting `inputs.json` has the byte count and SHA-256 recorded in `table-index.json`.

```sh
python explicit_penalty.py --frozen FROZEN --save-table inputs.json
python independent_recheck.py --inputs FROZEN --output independent-result.json
```
