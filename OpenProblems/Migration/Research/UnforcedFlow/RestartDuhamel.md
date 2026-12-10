# Local solutions of the angular equation

For a closed curve of turning number zero the tangent has a periodic angle. In the uniform arclength coordinate of period \(2\pi\) and in native time \(\tau\), write \(v=\theta_x\), \(w=\theta_{xx}\). Let \(D\) be the periodic primitive with symbol \(1/(in)\) for \(n\ne0\), and symbol zero at \(n=0\). The angular equation in the [comparison proof](RestartComparison.md) takes the form

\[
 \theta_\tau=-\theta_{xxxx}+N(\theta),\qquad
 N(\theta)=-\tfrac52 v^2w+vD\big(w^2-\tfrac12v^4\big).
\]

The unknown in the Lean proof is the sequence \(x_n(\tau)=(1+n^2)\widehat\theta_n(\tau)\). The path norm on \([0,h]\) is \(\|x\|=\sum_{n\in\mathbb Z}\sup_{\tau\in[0,h]}|x_n(\tau)|\). Every weighted initial sequence \(d\in\ell^1(\mathbb Z;\mathbb C)\) has a positive time \(h\) and a unique mild solution in the ball \(\|x\|\le\|d\|_1+1\). Here a mild solution satisfies the following integral equation in the stated norm at every mode, including zero.

\[
 x_n(t)=e^{-tn^4}d_n+(1+n^2)\int_0^t
 e^{-(t-s)n^4}\widehat{N(\theta)}_n(s)\,ds .
\]

Given an arbitrary continuous forcing sequence in this path space, the weighted integral has norm at most \(h+\sqrt h\) times the forcing norm. This follows by bounding the unweighted integral mode by mode and summing its time supremum. Differentiating an individual unweighted integral gives the scalar evolution \(g'_n=f_n-n^4g_n\). [Integral and gain of derivatives](../../Migration/RestartDuhamel.lean) · [Difference estimate](../../Migration/RestartDuhamelChange.lean)

Convolution has norm at most the product of the two path norms. The three multipliers taking \(x\) to \(v,w\), and a forcing sequence to its primitive, all have norm at most one. On a ball of radius \(R\), the nonlinear term therefore has norm at most \((7R^3+R^5)/2\) and Lipschitz constant at most \((21R^2+5R^4)/2\). [Convolution](../../Migration/RestartDuhamelProduct.lean) · [Angular nonlinearity](../../Migration/RestartDuhamelNonlinearity.lean)

The linear solution has norm bounded by \(\|d\|_1\). Choosing \(R=\|d\|_1+1\) and then \(h>0\) sufficiently small makes the integral equation a contraction of that closed ball into itself. The endpoint theorem constructs the fixed point and proves uniqueness there. For two solutions in the same ball with initial values \(a,b\), the path distance is at most \(\|a-b\|_1/(1-K)\), where \(K=(h+\sqrt h)(21R^2+5R^4)/2<1\). This proves continuous dependence on the launch data up to the initial time. [Local existence, uniqueness and dependence](../../Migration/RestartDuhamelExistence.lean)

Applying this result to the closed migration example also requires identifying the coefficient solution with the smooth real geometric flow, converting native time to physical time, and connecting the interval estimates to that flow. The [comparison proof](RestartComparison.md) describes these geometric steps.
