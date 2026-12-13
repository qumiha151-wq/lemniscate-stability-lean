# A seven-table comparison for the migrating curve

## Result

Keep the original two-layer Fourier–Chebyshev path and the analytic
restarted-flow comparison of [the comparison argument](../UnforcedTube.md). For each of the 454
half-slabs it suffices to use the archived full angular RMS estimate
\(A\) as the integrated angular load and \(195A/h\) as the angular load
per unit native time, where \(h\) is the duration of that half-slab.
The proof uses pointwise curvature caps throughout. [Lean estimates](../../../Migration/LaurentSlabEstimate.lean) cover the analytic reduction on each slab. [中文说明](README.zh.md)

The [rational check](check_tube.py) gives the following outward bounds.

| Quantity | Bound |
| --- | ---: |
| Maximum fraction of the curvature allowance | \(\le 0.353018\) |
| Maximum fraction of the gradient allowance | \(\le 0.595310\) |
| Maximum fraction of the log-length allowance | \(\le 0.000080687\) |
| Terminal position error | \(\le 0.000001667748885293\) |
| Terminal minimum before the rigid motion | \(\ge 0.232166193220222354\) |
| Separation from the initial maximum | \(\ge 0.010654592711702962\) |

In particular, under the input enclosures and the restarted-flow comparison,
the immersion after the rigid motion \((x,y)\mapsto(-x,9/40-y)\) starts
entirely above height \(0.00348839949\). At the certified terminal time
it lies entirely below \(-0.00716619322\). The two endpoint inputs are
the [independent endpoint estimates](../EndpointQuadrature/README.md) for the initial maximum and terminal
reference minimum, \(0.221511600508519392\) and
\(0.232167860969107647\), respectively. These two rational numbers
are stated explicitly at the end of the check. The new terminal position
error is subtracted from the reference minimum.

## Reproduction and scope

Place [check_tube.py](check_tube.py) and [seven.zip.b64](seven.zip.b64) in
one directory and run `python check_tube.py` with assertions enabled.
Python 3 with its standard library suffices. The program decodes the archive
in memory, verifies each JSON file by SHA-256, and checks all rows in order.

The seven files supply the angular RMS values, corrected geometry, curvature
caps, Jacobi smoothing constants, Riccati roots and the two mesh records.
The calculation uses neither the reduced tube table nor frequency-band
estimates. It checks the scalar comparison given these inputs. The earlier
spatial convolutions, angular quadrature, heat estimates, endpoint
enclosures and flow comparison remain external inputs. The rational check
does not constitute a Lean proof of those inputs.

## Time estimate with one residual per half-slab

Use normalized spatial measure \(dx/(2\pi)\). Let \(\xi\in[-1,1]\) denote
local time, \(v=\Theta_x\), \(w=\Theta_{xx}\), and \(D\) the periodic
mean-zero primitive after subtracting the mean. The normalized angular
residual of the time polynomial of degree 16 is
\[
 R=2\Theta_\xi+h[\Theta_{xxxx}+\tfrac52v^2w-vD(w^2-v^4/2)] .
\]
It has time degree at most 80. On every row \(A\) is the recorded
`angular_rms` multiplied by \(1.000001\) and bounds
\(\bigl(\tfrac12\int_{-1}^1\|R(\xi)\|_2^2d\xi\bigr)^{1/2}\).
Write \(F(u)=\|R(\cos u)\|_2^2\) and
\(S=\pi^{-1}\int_0^\pi F(u)\,du\).
Cauchy–Schwarz on the \(m=161\) possible Laurent frequencies gives
\(F(u)\le M=mS\). Set \(d=\pi/(2m)\).
On \(0\le u\le\pi/2\) use \(\sin u\ge2u/\pi\), so
\[
 (1-m\sin u)F(u)\le M\max(1-u/d,0).
\]
The other half admits the reflected triangle. Their total area is
\(Md=\pi S/2\), so
\[
 \pi S\le m\int_0^\pi F(u)\sin u\,du+\pi S/2
       \le2m A^2+\pi S/2,\qquad S\le644 A^2/\pi\le216 A^2.
\]
In particular \(\sup_\xi\|R(\xi)\|_2\le\sqrt{161\cdot216}\,A\le195A\).
The actual load is \(R/h\). Cauchy–Schwarz in native time gives the
integrated bound \(A\) directly from its RMS. For the normal \(N=iT\),
\(T=e^{i\Theta}\), the operators \(R\mapsto D(NR)\) and
\(R\mapsto\langle NR\rangle\) both have norm at most one on spatial
\(L^2\), by the multiplier bound and Cauchy–Schwarz, respectively.

## Geometric estimates

The upper bound on \(\rho|\langle T\rangle|\) starts at
\(8\cdot3.1\cdot10^{-33}\). Its increase is bounded by \(\rho_{\rm hi}A\)
on a half-slab. Divide the accumulated bound by the current
\(\rho_{\rm lo}\) to obtain \(G\ge|\langle T\rangle|\).

Let \(r\) be the Riccati root for the slab. The three pointwise reference
caps in units \(r,r^2,r^3\) already bound the older unprojected angular
derivatives, since the metric correction in their construction was added
to the raw Fourier bound. Add \(10^{-10}\) to each normalized cap to
cover the perturbation to the corrected polynomial. This is checked
against the recorded sum of nonnegative contributions, which includes
the old metric correction and the derivative differences.
Write \(v_*,w_*,j_*\) for the resulting bounds in unscaled units.
The fourth derivative is bounded by \(q_*=K(2K+1)j_*\), since each
Fourier coefficient of the third derivative is at most \(j_*\).
The normalized displacement from the older metric is bounded by
\[
 \epsilon=10^{-10}+G\max\left\{
 \frac{7v_*+13w_*}{r},\
 \frac{9w_*+6v_*^2+13j_*}{r^2},\
 \frac{11j_*+18v_*w_*+8v_*^3+13q_*}{r^3}\right\}.
\]
The check enforces \(G<10^{-9}\) and \(\epsilon<10^{-7}\), within
the \(10^{-5}\) tolerance of the smoothing constants.

For \(H=w^2-v^4/2\) the derivative of \(DH\) is bounded in absolute
value by \(2\|H\|_\infty\). Its oscillation over a period is at most
\(4\pi\|H\|_\infty\). Since \(DH\) has zero mean,
\(\|DH\|_\infty\le16(w_*^2+v_*^4/2)\).
Thus the geometric correction multiplied by the width is bounded by
\[
 c=hG\,[7j_*+16v_*w_*+12v_*^3+
          1.02(16(w_*^2+v_*^4/2)+v_*w_*)] .
\]
With \(B=\rho_{\rm hi}\sqrt{\rho_{\rm hi}(1+G)}\), use
\(I=B(A+c)\) for the integrated physical load and
\(U=B(195A+c)\) for its supremum multiplied by \(h\).

## Scalar propagation

Set \(e_i=\exp(1.005 h_i r_i^4)\).
The physical path norm is bounded by the recursion
\(P_i=e_i(P_{i-1}+I_i)\) starting from zero.
Use the archived Jacobi smoothing constants for each target slab.
The check verifies against exact mesh widths that the retained earlier
slabs cover the native smoothing window and its precursor.
It includes all loads in the fixed-window term. For a derivative of
order \(n=0,1,2,3\), set \(a=(2n+1)/8\). The additional recent term
before the common smoothing and metric factors is bounded by
\[
 \sum_{k=\mathrm{past}(i)}^i
 \left(\prod_{j=k}^i e_j\right) U_k(0.99h_k)^{-a}/(1-a).
\]
This integrates the singular power over the full width of every retained
source interval. The log-length estimate uses the pointwise bound
\(Vr\) for the trial's spatial RMS curvature variable, with \(V\) its
normalized tube cap. The curvature and gradient formulas then use
\(88/7\) in place of \(4\pi\). The smoothing bound of order zero gives
the terminal position error.

Decimal inputs are read as rationals. The code allows a factor
\(1.000001\) for positive upper bounds and its reciprocal for lower
bounds, retaining the exact rational time widths, Riccati roots and
dyadic tube radii. Positive intermediate bounds are rounded upward
on a \(2^{-160}\) grid. Integer square roots give upper square and
eighth roots checked by raising to the original power. The exponential
bound follows from \(e^x\le(1-x/2^{24})^{-2^{24}}\) for \(0\le x<1\),
with upward rounding at each squaring.
