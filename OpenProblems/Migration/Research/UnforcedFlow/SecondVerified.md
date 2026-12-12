# The primitive comparison

For the [archive witnesses](QuarterWordEnergies.md) with second derivative
$W$, square approximation $U$, mean $m$ and primitive $Q$, the theorem
**second_verified** in [SecondVerified.lean](../../Migration/SecondVerified.lean)
proves
$$
\sum_{j,n}|(W^2-U^2/2-m-\partial_x Q)_{j,n}|^2\leq 10^{-12}.
$$

## Input and height estimate

[SecondShape](../../Migration/SecondShape.lean) multiplies the error by
$2^{117}$ and obtains an integer array. Its products use the same
$2^{58}$ scaling as the [first comparison](FirstVerified.md).
The estimate in [SecondReady](../../Migration/SecondReady.lean) bounds
the sum of coefficient norms of the unscaled error by $10^{12}$.
For example, differentiation multiplies the norm of the primitive by
at most 5400 because the primitive has that spatial cutoff.
Hence twice the square of the sum of coefficient norms after scaling
is strictly less than $2^{320}$, the radix for
[energy extraction](FirstEnergyDigits.md).

## Exact checks

[SecondDigits](../../Migration/SecondDigits.lean) supplies candidate
values for all spatial rows of $W$, $\partial_x Q$ and $m$.
The kernel checks them against the archive and the generated witnesses.
The square approximation uses the same verified rows as in the first
comparison. [SecondGather](../../Migration/SecondGather.lean)
combines these values at the correct spatial offsets and proves
the temporal symmetry of the resulting energy calculation.
The 21 central digits for nonnegative temporal frequencies are checked in
[SecondNumbers0](../../Migration/SecondNumbers0.lean),
[SecondNumbers1](../../Migration/SecondNumbers1.lean),
[SecondNumbers2](../../Migration/SecondNumbers2.lean) and
[SecondNumbers3](../../Migration/SecondNumbers3.lean).
The sum including both signs is
$$
5803357014626892247943581176972935815497537174435906279920,
$$
with denominator $2^{234}$.

For the four windows of the first archive, **solution_of_third_energy**
now requires only the third comparison in addition to the hypotheses
on the physical input curve.
