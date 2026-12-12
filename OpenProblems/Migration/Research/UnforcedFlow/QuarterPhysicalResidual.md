# The archived angle and its differential residual on four windows

The [four-window comparison](QuarterValidation.md) requires a path with specified traces and two integral estimates on each window. The path and all of its traces are now proved directly from the archived coefficient list. The two integral estimates follow from tests on the instantaneous phase rate. Those tests still require coefficient bounds.

## The path from the archive

Let $H=2^{-43}$ be the native-time width of the first slab and $h=H/4=2^{-45}$. Write $A(\tau,x)$ for the real archive angle, including the additive $\pi$. Its raw coefficients are the integers from [the first angle list](../../Migration/FourierEarly000Angle.lean) divided by $2^{57}$. For $i=0,1,2,3$ the actual spectrum has entries
$$
 a_{i,n}(t)=(1+n^2)\widehat{A(ih+t,\cdot)}(n),\qquad 0\le t\le h.
$$
The [construction](../../Migration/QuarterArchiveTrace.lean) proves spatial periodicity and four jointly continuous spatial derivatives. The smooth slab construction yields summability of the time suprema of the weighted entries. Fourier inversion recovers $A$ everywhere on the real line. The resulting path satisfies the trace condition for all four windows.

The phase parameter $\arccos(2\tau/H-1)$ has singular derivatives at the outer endpoints. Each time harmonic is nevertheless a polynomial in $2\tau/H-1$. The [clock calculation](../../Migration/QuarterArchiveRate.lean) proves this by the two-step cosine recurrence. Differentiating the polynomials gives a continuous formula $D$ for the time derivative of the archived angle, valid in the interior and continuously extended to the ends. The [forcing projection](../../Migration/QuarterArchiveForcing.lean) integrates $D+\partial_x^4 A$ against the spatial characters to give the forced coefficient equations, with the correct factors $1+n^2$.

## A test on the instantaneous equation

Let $\mathcal P$ denote the periodic primitive after subtracting the mean, normalized to zero mean. Set
$$
 \mathcal R=-\partial_x^4 A-\tfrac52 A_x^2 A_{xx}
       + A_x\mathcal P(A_{xx}^2-A_x^4/2)-D.
$$
For each window, the first sufficient hypothesis is a summable sequence $b_{i,n}$ satisfying
$$
 |\widehat{\mathcal R(ih+t,\cdot)}(n)|\le b_{i,n}
 \quad (0\le t\le h),\qquad \sum_{n\in\mathbb Z}b_{i,n}\le48 .
$$
The [modal estimate](../../Migration/QuarterModalDefect.lean) uses variation of constants on the open time interval and continuity at its endpoints. At $K=2048$ one has $2hK^4=1$. In the coordinates multiplying mode $n$ by $\max(1,n^2/K^2)/(1+n^2)$ the integrated defect therefore has norm at most $48h\le137/10^{14}$. There is no loss in the coefficient of $h$.

For the second test write $N$ for the nonlinear spectral forcing, without the fourth-order heat term, and $E$ for the same diagonal coordinate change. The sufficient inequality on each closed ball $\|E(x-a_i)\|,\|E(y-a_i)\|\le10^{-7}$ is
$$
 \|N(x)-N(y)\|\le\frac{0.56}{h}\|E(x-y)\|.
$$
The norm on spectral paths is the sum of time suprema. The same matched heat estimate gives the required $0.56$ bound for the integral map.

The [final theorem](../../Migration/QuarterPhysicalResidual.lean) identifies the Fourier coefficients of $\mathcal R$ using the actual spatial stress primitive. With both displayed tests on all four windows it yields the unique mild trajectory and the original error budgets from the true initial modes of the prescribed starting curve. The two coefficient tests are hypotheses of this theorem. It certifies neither their numerical values nor migration at the eventual terminal time.

[Module hashes and kernel audit](QuarterPhysicalResidualVerification.json)
