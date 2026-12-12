# Quadratic verification of the first residual

[QuarterQuadratic.lean](../../Migration/QuarterQuadratic.lean) gives a second
route to existence, uniqueness and tracking for the first four windows.
It uses the unconditional [moment estimate](QuarterKernelMoments.md).
Its one finite premise [QuadraticTest](../../Migration/QuadraticBoxes.lean)
is independent of the earlier [grid comparison](QuarterIntegerResidual.md).
The concrete test below is verified externally in integer arithmetic.
Formal verification of the numerical test remains open.

## Three errors and one mass

Let $V$ and $W$ denote the first and second spatial derivatives of the
archived angle. Let $L$ be the fourth spatial derivative plus the physical
time derivative. Write $A$ for the primitive in the spatial variable
with zero spatial mean. All products are Laurent convolutions in two
variables. The exact residual is
$$
 F=V A(W^2-V^4/2)-5V^2W/2-L .
$$
For an array $a$ let $M(a)=\sum_{j,n}|a_{j,n}|$ and
$E(a)=\sum_{j,n}|a_{j,n}|^2$.
Take four arrays $U,Q,m,R$ supported on $|j|\le10,\ |n|\le5400$,
with $Q$ zero at spatial index zero and $m$ supported only at this index.
Form
$$
 e_1=V^2-U,\quad e_2=W^2-U^2/2-m-\partial_x Q,\quad
 e_3=VQ-5UW/2-L-R .
$$
The four required inequalities are
$$
 E(e_1)\le10^{-24},\qquad E(e_2)\le10^{-12},\qquad
 E(e_3)\le10^{-6},\qquad M(R)\le42 .
$$

Each error has at most $41\cdot21601<10^6$ possible coefficients.
Cauchy–Schwarz gives mass bounds $10^{-9},10^{-3},1$.
Since $M(V)\le965$, both $M(V^2)$ and $M(U)$ are below $933000$.
Expanding $V^4-U^2=e_1(V^2+U)$ costs less than $10^{-3}$ after division
by two. The primitive has mass norm at most one and annihilates $m$.
It follows that
$$
 M(A(W^2-V^4/2)-Q)\le2\cdot10^{-3}.
$$
The [formal error estimate](../../Migration/QuadraticError.lean) combines
this with $M(W)\le185000$ to obtain
$$
 M(F)\le42+1+965(2\cdot10^{-3})+\tfrac52\,185000\cdot10^{-9}\le45.
$$
Summing the temporal moduli separately at each spatial frequency therefore
gives a summable envelope of total mass at most $45$ on every window.
This meets the required bound of $48$.

## Concrete arithmetic

Run the [integer comparison](quadratic_test.py) with Python and
python-flint from this directory.

~~~sh
python quadratic_test.py
~~~

Let $D=2^{58}$. The inputs and witnesses all have denominator $D$,
and the three quadratic expressions have denominator $2D^2$. Round each
coordinate of $V^2$ to a multiple of $2^{-52}$ to obtain $U$. Compute the
spatial mean and the normalized primitive of $W^2-U^2/2$ and round to
multiples of $2^{-40}$ to obtain $m$ and $Q$. Round $VQ-5UW/2-L$ to
multiples of $2^{-19}$ to obtain $R$. At each step restrict the witness
to the stated box. Ties round toward positive infinity on the positive
spatial frequencies. The negative frequencies follow by conjugation.
The test checks the errors after these operations and allows any other
witnesses satisfying the four inequalities.

For each time row of an error, let $z(X)$ be its integer numerator shifted
by $10800$ powers of $X$. Conjugate symmetry gives the row energy as the
coefficient at $X^{21600}$ of $z(X)^2$, divided by $(2D^2)^2$. The script
compares this central coefficient with direct summation, and doubles the
rows with positive time index. The [recorded results](quadratic_test.json)
give exact integer ratios. The three energies are approximately
$1.603\cdot10^{-27}$, $2.102\cdot10^{-13}$ and $8.201\cdot10^{-8}$.
The majorant for $M(R)$ is below $40.974$.
