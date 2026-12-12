# The first energy comparison

The theorem **first_verified** in [FirstVerified.lean](../../Migration/FirstVerified.lean)
checks the first of the three energy inequalities for the
[generated witnesses](QuarterWordEnergies.md).
For the archived slope $V$ and the square witness $U$, the target is
$$
 \sum_{j,n}|(V^2-U)_{j,n}|^2 \le 10^{-24}.
$$

## Numerical inputs to the proof

The Laurent polynomial $2^{116}(V^2-U)$ has Gaussian integer coefficients.
Its denominator-free row energies can be read from central
[base-$2^{320}$ digits](FirstEnergyDigits.md).
[FirstDigits](../../Migration/FirstDigits.lean) proposes the spatially packed
values for the eleven nonnegative time rows of each of $2^{58}V$ and
$2^{58}U$ directly from the archive. Each proposed real or imaginary
integer represents a spatial interval in $[-5400,5400]$. The kernel
compares these packed values with the two actual input lists. The code
uses [local spatial shifts](../../Migration/EnergyColumns.lean) within
each list chunk and [exact addition](../../Migration/EnergySplit.lean)
for longer rows. The packed values are ordinary integer terms.
The proof does not rely on the correctness of the proposal algorithm.

## Producing the energy

[FirstGather](../../Migration/FirstGather.lean) proves the convolution
formula for the checked input values. The time indices of the product
run from $-20$ to $20$. Reflection in time leaves the evaluated rows
unchanged, so 21 direct checks suffice. They verify the constant row
in [FirstNumbers0](../../Migration/FirstNumbers0.lean), rows 1–5
in [FirstNumbers1](../../Migration/FirstNumbers1.lean), rows 6–10
in [FirstNumbers2](../../Migration/FirstNumbers2.lean) and rows 11–20
in [FirstNumbers3](../../Migration/FirstNumbers3.lean).
After accounting for both signs, the energy numerator is
$$
 11063402405810335988255846275642891362745532.
$$
Its denominator is $2^{232}$. The extra factor of four in both terms
of the [external calculation](quadratic_test.json) comes from its
common denominator $2^{117}$ for all three error arrays.

The theorem **solution_of_last_energies** requires the second and third
energy comparisons. These concern the primitive witness and the forcing
residual, respectively. The solution and tracking conclusion covers the
four windows of the first archive.
