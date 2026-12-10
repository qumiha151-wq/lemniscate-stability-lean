# From a small initial radial spectrum to physical length

Write \(w_n=1+|n|/m\), \(P=2\pi m\), and
\[
 M_j(C,\tau)=\sum_n w_n^j |C_n(\tau)|,\qquad \varepsilon=2^{-22}.
\]
For each smooth radial solution the intended \(C_n\) are the Fourier
coefficients of the normalized radial height. Its nonlinear forcing has
coefficients \(G_n\). The Lean theorem `length_from_initial_forcing`
establishes a conditional implication for these two paths. Its hypotheses
are local absolute summability and continuity, the mode equations
\[
 C_n' + \lambda(n/m)C_n=G_n ,
\]
the initial bound \(M_1(C,0)<\varepsilon\), and the pointwise estimate
\(M_1(G,\tau)\le M_5(C,\tau)/512\) whenever
\(M_1(C,\tau)<\varepsilon\) at positive time. The latter hypothesis
concerns only the part of the trajectory inside the initial neighborhood.

The theorem concludes that \(M_1\) stays below \(\varepsilon\) for
all positive times. On every finite interval smallness allows half of
the linear damping to absorb the nonlinearity. Continuity and a
first-hitting-time argument then imply
\[
  M_1(C,\tau)\le 512 M_1(C,0)/\tau \qquad(\tau>0).
\]
The underlying complex mode inequality holds at zeros, and the full
infinite path estimate supplies summability of the endpoint and of the
accumulated four-derivative gain. Integration in time commutes with
the spectral sums under the stated finite-interval integrability
hypotheses.

Absolute convergence of the actual reconstructed radial Fourier series
and its termwise spatial derivative bounds
\(\sup_y(|h|+|h_y|)\) by \(M_1\). For every actual radial immersion
its intrinsic speed satisfies
\[
  |\sqrt{(1+h)^2+h_y^2}-1|\le |h|+|h_y|.
\]
Integration gives the true material length. For a positive physical
scale \(R(t)^4=K+2t\) and any normalized clock \(\tau(t)\to\infty\),
the formal theorem concludes \(L(t)^4/t\to 2P^4\). The curvature need
not be bounded in any of the slope-to-length estimates.

Two algebraic verifications support the missing nonlinear identification.
The absolute 120-term jet majorant at \(1/8\), including the two analytic
denominators, is strictly below five in exact rational arithmetic.
Any nonnegative degree series with this budget gives the requisite
\(1/512\) absorption at the explicit radius. For an arbitrary product
of angular derivatives, the coefficient at an integer frequency is the
sum of all its frequency tuples with that output. Regrouping the full
absolutely convergent series preserves the tame estimate.

For the smooth geometric basin theorem, the outstanding formal steps
are identification of the full rational nonlinear forcing with its
absolutely convergent expansion in these output coefficients, Fourier
projection of the actual radial spacetime equation, and continuation of
the polar chart from initial data. The sharp length limit is formally
proved once the stated coefficient hypotheses hold. The further
curvature convergence in the companion manuscript uses a smoothing
subsequence and the published expanding-circle stability theorem.
