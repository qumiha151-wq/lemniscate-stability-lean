# Packed Taylor certificates for the four physical shooting profiles

The [center and broad step theorems](../../SolitonClassification/AxisPackedPhysical.lean) verify the support flow and the derivative of that flow using signed integer polynomial products. The [four interior cells](../../SolitonClassification/DensePackedPhysical.lean) use physical steps 380, 435, 551 and 604 of the four shooting profiles. Each cell establishes the same statement as the corresponding shared-series calculation. The theorem covers every initial value in the stated boxes.

## Integer arithmetic

For a finite low-order-first list of signed coefficients, define $P_B(a)=\sum_j a_j B^j$. If $B=2H$ and $|a_j|\le A$, $|b_j|\le D$, the strict bound $\operatorname{len}(a)AD<H$ controls every coefficient of $a*b$. The balanced digit is $((t+H)\bmod B)-H$, and its successor is $\lfloor(t+H)/B\rfloor$. Multiplying $P_B(a)$ and $P_B(b)$ recovers all signed convolution coefficients under this bound, including for sequences with negative coefficients. [Lean digit theorem](../../SolitonClassification/AxisPackedDigits.lean)

For coefficient balls $a\pm r$ and $b\pm s$, the center of the unrounded product is $a*b$. A radius is $(|a|+r)*(|b|+s)-|a|*|b|$. Here the absolute value acts on individual coefficients. The radius coefficient is the sum of the terms $|a_i|s_j+r_i|b_j|+r_i s_j$ for $i+j=n$. Three integer polynomial products suffice for the center and radius together. The proof bounds their error on arbitrary real inputs contained in the balls. [Lean radius theorem](../../SolitonClassification/AxisPackedRadius.lean)

Each state coefficient is enclosed by the integer witness at scale $S=10^{28}$. A row of the differential equation gives an unrounded interval with center $C$ and radius $R$. If the target witness is $(c,r)$ and its positive integer divisor is $d$, the checker verifies $|dc-C|+R\le dr$. The divisors include the factor $n+1$ in differentiated Taylor rows. The full recurrence uses $H=2^{255}$ and checks the bound $3(N+1)A^2<H$ with $A=2^{115}$. The source stores input digits in a separate base sized to each row. The proof checks the decoded entries and their bounds. [State coefficients](../../SolitonClassification/AxisPackedState.lean) · [Differential coefficients](../../SolitonClassification/AxisPackedColumn.lean)

The last steps apply outward-rounded Horner evaluation and the existing analytical Taylor remainder estimates. The input boxes, time increment, six-component output boxes and two variational boxes coincide with the existing traces. The permitted kernel axioms are listed in the [verification record](PackedKernelVerification.json). [Physical endpoints](../../SolitonClassification/AxisPackedEndpoint.lean)

## Measurements

| Physical cells | Method | Process CPU, s | Elapsed, s | Compiled bytes |
|---|---|---:|---:|---:|
| Four interior broad cells | Original | 171.58 | 268.44 | 761712 |
| Four interior broad cells | Shared state | 121.31 | 157.47 | 757528 |
| Four interior broad cells | Packed coefficients | 72.08 | 75.41 | 1338552 |
| 28 consecutive broad cells | Shared state | 458.67 | 545.50 | 2347576 |
| 28 consecutive broad cells | Packed coefficients | 206.77 | 228.20 | 6017520 |

All timings include importing the dependencies. The 28-cell comparison uses profile zero, indices 4 through 31. Across the 7884 center and broad steps in the four complete input tapes, an independent Python calculation compared 94608 packed products with direct integer convolution and checked 2215404 coefficient enclosure inequalities. The largest scalar product bound used 199 bits. The count of completed end-to-end shooting proofs is recorded in the [profile table](FourAxisReplay.md).

## Reproduction

Run the original replay to generate the input traces and canonical sources. Then run the [packed converter](packed_leaf.py) with the canonical source, trace directory and a separate output file. The existing installer recognizes this conversion after checking its bytes against the regenerated trace. With the Lean module in the classification project, run Lake for the corresponding module name.
