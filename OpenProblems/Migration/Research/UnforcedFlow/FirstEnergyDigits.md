# Reading a row energy from one integer

For an integer Laurent array $p$ let $M$ denote its total mass and let
the spatial support lie in $[-N,N]$. Assume $p_{j,-n}=\overline{p_{j,n}}$.
For a radix $B=2^w$ with $2M^2<B$, define
$$
 P_j=\sum_{n=-N}^N p_{j,n}B^{n+N},\qquad r_j=\Re(P_j^2).
$$
The [row theorem](../../Migration/EnergyRow.lean) proves
$$
 \left\lfloor\frac{2r_j+B^{2N}}{2B^{2N}}\right\rfloor\bmod B
   = \sum_n |p_{j,n}|^2 .
$$
This identity allows signed integer components and a negative value of
$r_j$. The coefficient at degree $2N$ in the polynomial square pairs
the spatial modes $n,-n$, giving the sum of squared moduli. All higher
powers are divisible by $B^{2N+1}$. After division by $B^{2N}$ the
[lower powers](../../Migration/EnergySum.lean) contribute at most
$M^2/B$ in absolute value. The nearest integer is therefore unique and
its [digit](../../Migration/EnergyDigit.lean) modulo $B$ is the exact
central coefficient, which belongs to $[0,B)$.

[EnergyPack](../../Migration/EnergyPack.lean) shows how to evaluate the
Laurent product by a convolution of packed rows in the time variable.
[EnergyClosure](../../Migration/EnergyClosure.lean) and
[EnergyInput](../../Migration/EnergyInput.lean) verify the necessary
symmetry and integrality, including the time and spatial multiplicities
in the archived list representation.

## Application to the first comparison

In the notation of [the quadratic certificate](QuarterQuadratic.md),
take $p=2^{116}(V^2-U)$, $N=10800$ and $w=320$.
[FirstShape](../../Migration/FirstShape.lean) verifies all support,
integrality, symmetry and height conditions for this specific input.
For each time row $-20\le j\le20$ one can therefore use a single
integer $r_j$ equal to the real component of the packed square.
The [summation theorem](../../Migration/EnergyRowsTotal.lean) proves the
first energy comparison whenever the sum of the resulting digits,
multiplied by $10^{24}$, is at most $2^{232}$.

This step proves the extraction procedure. The numerical row identities
and the integer total are inputs to **first_of_digits**. The second and
third comparisons in [the tracking theorem](QuarterWordEnergies.md) also
remain to be certified in Lean.
