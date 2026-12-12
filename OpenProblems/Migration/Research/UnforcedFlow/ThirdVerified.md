# The forcing comparison on the first archive

[ThirdVerified](../../Migration/ThirdVerified.lean) establishes the last
of the [three energy bounds](QuarterWordEnergies.md). Write $V$, $W$
and $F$ for the first, second and fourth spatial derivatives of the
archive angle, and $T$ for its time derivative. Write $U$, $Q$ and $R$
for the square, primitive and residual witnesses. The theorem
**third_verified** proves
$$
  \sum_{j,n} |(VQ-\tfrac52 UW-F-T-R)_{j,n}|^2 \le 10^{-6}.
$$

## Time derivative

The archive represents time through Chebyshev polynomials. In the
time phase $u$ let $B_k=e^{iku}+e^{-iku}$, and let $H_k$ be the Laurent
array representing the physical time derivative of the $k$th polynomial.
The integer recurrence proved in [RateClock](../../Migration/RateClock.lean) is
$$
 H_0=0,\qquad H_1=2^{44},\qquad
 H_{k+2}=2^{44}B_{k+1}+B_1H_{k+1}-H_k.
$$
It applies at the two endpoints of the time interval as well.
The coefficient norm sum is bounded by $2^{44}3^k$.
[RateFees](../../Migration/RateFees.lean) checks an integer bound on
the weighted source coefficients. [RateBudget](../../Migration/RateBudget.lean)
then controls the coefficient norm sum of the time derivative.
[RateModes](../../Migration/RateModes.lean) and
[RateGather](../../Migration/RateGather.lean) evaluate each harmonic
and then sum its contribution to all output time rows.

## Combining the arrays

[ThirdShape](../../Migration/ThirdShape.lean) clears the denominator
$2^{117}$. [ThirdReady](../../Migration/ThirdReady.lean) verifies the
support, integrality, spatial conjugacy and height needed for
[exact energy extraction](FirstEnergyDigits.md).
The [candidate columns](../../Migration/ThirdDigits.lean) for $F$,
the time derivative basis, $Q$ and $R$ are checked against the actual input
rows. [ThirdGather](../../Migration/ThirdGather.lean) reuses $V$, $U$
and $W$ from the [first](FirstVerified.md) and [second](SecondVerified.md)
comparisons, evaluates both products, and places all five terms at the
same spatial offset. The 21 distinct energy digits checked in
[ThirdNumbers0](../../Migration/ThirdNumbers0.lean),
[ThirdNumbers1](../../Migration/ThirdNumbers1.lean),
[ThirdNumbers2](../../Migration/ThirdNumbers2.lean) and
[ThirdNumbers3](../../Migration/ThirdNumbers3.lean) give a total of
$$
 2264149073895813572214225249640830975174048988796398765067190272
$$
after including the negative time frequencies. The denominator is $2^{234}$.

## Uniform residual bound

[VerifiedLaunch](../../Migration/VerifiedLaunch.lean) applies the three
inequalities and obtains $\operatorname{mass}(\mathrm{residualSeries})\le45$.
The spatial-frequency envelope can be chosen once for the entire interval.
Writing $h=2^{-45}$ and $r(t)$ for the physical residual, the theorem
**verified_residual_sup** proves summability and
$$
 \sum_{n\in\mathbb Z}\sup_{0\le t\le 4h}|\widehat{r(t)}_n|\le45.
$$
Each supremum is taken before summation.
Together with the [verified moment bounds](QuarterKernelMoments.md), this
establishes all four instances of **StepBounds** in **verified_steps**.

## Scope of the solution theorem

The theorem **verified_launch** accepts any initial Fourier datum within
the incoming budget of the archived trace. For every resulting fixed
point, **verified_end** gives a weighted error strictly below $6/10^9$
at the outgoing trace, relative to the end of the fourth window.


**solution_of_verified_energies** combines all three verified inequalities.
Given a closed material input of the prescribed period and the specified
initial curve, the Picard map has a unique fixed point on the first four
windows. It stays within the individual tracking budgets. The theorem
is local to these windows. Proving migration also requires continuation
and a geometric separation test.
