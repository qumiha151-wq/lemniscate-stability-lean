# Four validated windows give one mild solution

The [archived launch](RiccatiForm/FirstLaunch.md) gives an initial weighted error at most \(201/10^{12}\). The comparison here uses four subintervals of length \(h=2^{-45}\) in the native angular time of the first slab. Write
\[
 w_n=\max(1,n^2/2048^2),\qquad \|v\|_w=\sum_n w_n\sup_{0\le t\le h}|v_n(t)|
\]
for angle coefficients. The stored coefficients already contain a factor \(1+n^2\). The [coordinate change](../../Migration/QuarterCoordinates.lean) therefore multiplies by \(w_n/(1+n^2)\). It has a bounded inverse. Time evaluation and propagation by the homogeneous fourth-order heat equation have norm at most one in these coordinates.

For a comparison path \(A\) on a subinterval, [StepBounds](../../Migration/QuarterValidatedStep.lean) asks for an integral residual of at most \(137/10^{14}\) with incoming data \(A(0)\), and a Lipschitz bound \(56/100\) on the nonlinear Duhamel term in the closed ball of radius \(10^{-7}\) about \(A\). The initial error is carried forward from the exact solution. If the four bounds hold, then
\[
 E_0=201/10^{12},\qquad E_{j+1}=(E_j+137/10^{14})/(1-56/100)
\]
bounds the error throughout subinterval \(j\) by \(E_{j+1}\), strictly below \(6/10^9\). The [four-step proof](../../Migration/QuarterFourSteps.lean) justifies all radii and the propagation of traces.

A [restart identity](../../Migration/QuarterRestartIdentity.lean) splits the integral at a time interface for an arbitrary iterate. It yields a [joining lemma](../../Migration/QuarterJoin.lean), then a [finite concatenation theorem](../../Migration/QuarterCombined.lean). These give the original mild equation on the whole interval, with uniqueness among mild solutions, without imposing a ball restriction on the alternative solution.

The [specialization to the archived coefficients](../../Migration/QuarterArchived.lean) proves the incoming bound in the same norm directly from the 500-mode initial curve and derives interface matching from the common Fourier formula. Its conclusion is conditional on identifying the four comparison paths with the archived traces and proving StepBounds for each. The independent numerical calculations do not discharge these hypotheses in Lean. Neither this first-slab result nor the initial comparison proves the terminal half-plane inequality.
