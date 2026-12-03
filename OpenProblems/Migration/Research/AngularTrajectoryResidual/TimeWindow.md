# Time-window separation for the integrated reference

Throughout a terminal time interval, the continuously integrated angular reference lies strictly above the entire exact initial curve. In the table, \(\xi\) is the Chebyshev coordinate on the final slab of [the angular trajectory](WholePathValidation.md). Each gap is a lower bound for the minimum height at **every** time in the window minus the maximum height at the initial time.

| Range of \(\xi\) | Normalized duration (rounded down) | Strict reference gap |
|---|---:|---:|
| \([0,1]\) | \(2.33865\times10^{-5}\) | \(0.003516847\) |
| \([1/4,1]\) | \(1.75399\times10^{-5}\) | \(0.006360215\) |
| \([1/2,1]\) | \(1.16932\times10^{-5}\) | \(0.009095583\) |
| \([3/4,1]\) | \(5.84663\times10^{-6}\) | \(0.011727016\) |
| \([7/8,1]\) | \(2.92331\times10^{-6}\) | \(0.013004896\) |

The calculation uses the prescribed approximate angular path and its continuously integrated scale and vertical center. The resulting positive-duration target intervals can be used to validate the true evolution. The exact initial curve and the single-time integrated lift are described in [IntegratedHeight.md](IntegratedHeight.md).

## Uniform proof

The checker divides \([0,1]\) into 96 equal intervals. At each midpoint it evaluates the finite Chebyshev sums at an exact rational argument before converting the Fourier coefficients to binary64 with a normwise error allowance. It reconstructs the signed spatial primitive on 16384 nodes with the certified radix-two Fourier and real sine estimates from the single-time certificate. A complex-strip majorant bounds the spatial Fourier tails throughout the interval in time. At a spatial minimum the derivative of the height vanishes, so the spatial mesh costs at most \(\rho_{\max}\|\theta_x\|_\infty(\pi/16384)^2/2\).

Let \(c,\ell\) be the reference polynomials for center and log scale. The height obtained from these polynomials has Lipschitz constant in the time coordinate \(\xi\) at most
\[
 \sup|c'|+2\rho_{\max}\bigl(\sup|\ell'|+\sup\|\theta'\|_2\bigr).
\]
For the zero-mean spatial primitive \(D\), \(\|Df\|_\infty\le(\pi/\sqrt3)\|f\|_2<2\|f\|_2\), with normalized spatial measure. Each Chebyshev mode of degree \(l\) has derivative bounded by \(l^2\). The checker sums these derivative bounds and multiplies by \(1/192\). It adds the all-time scalar error from the integrated-lift certificate using the largest scale on this slab. The lower endpoints are rounded down at denominator \(10^{18}\). Run `python replay_window.py` from this directory with the existing dependencies.

## A criterion using one time in the window

Let \(Y\) be the reference and \(X\) a true closed flow, with a common periodic spatial coordinate \(x\in\mathbb{R}/2\pi\mathbb Z\) at each time in one of the windows \(J\). Take vertical differences \(u(t,x)=X_y(t,x)-Y_y(t,x)\). For any \(a>0\), if
\[
  \frac1{|J|}\int_J\big(\|u(t)\|_2^2+a^4\|u_{xx}(t)\|_2^2\big)\,dt
  < \frac{g_J^2}{1+\pi/(\sqrt2\,a)},
\]
where \(g_J\) is the listed gap, the true flow migrates at some time in \(J\). By Cauchy–Schwarz on the Fourier series, the pointwise bound for \(\|u\|_\infty^2\) is the parenthesized quantity times \(\sum_{k\in\mathbb Z}(1+a^4k^4)^{-1}\). Comparison of the positive decreasing summand with its integral gives the displayed factor, using \(\int_0^\infty(1+s^4)^{-1}\,ds=\pi/(2\sqrt2)\). The strict inequality gives a time with true height error smaller than \(g_J\) everywhere. Bounding the left side for the actual flow remains open. A time reparametrization is allowed if each window label selects a true time later than the initial slice.
