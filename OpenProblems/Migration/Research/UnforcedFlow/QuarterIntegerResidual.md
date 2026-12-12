# Integer residual for the first archived slab

The first slab has native width $H=2^{-43}$ and four closed windows of width $h=H/4$. The [physical error criterion](QuarterPhysicalResidual.md) needs a summable envelope of the Fourier coefficients of the residual, of total mass at most $48$. An exact integer calculation gives the common upper bound $40.982242$ for all four windows. Lean proves the reduction to one finite coefficient comparison. The large product computation for this comparison is external to Lean. The separate nonlinear stability condition on pairs of paths still has to be proved.

## The series used in the comparison

Put $u=\arccos(2\tau/H-1)$, $J=10$, $M=3697$ and $D=2^{58}$. The [archive](../../Migration/FourierEarly000Angle.lean) stores one quadrant with denominator $2^{57}$. For $j>0$ let $a_{j,n}$ be the stored complex integer, using zero for missing entries. Double the stored integers for $j=0$ and extend by $a_{-j,n}=a_{j,n}$ and $a_{j,-n}=\overline{a_{j,n}}$. Then the angle is
$$
 A(\tau,x)=\pi+D^{-1}\sum_{|j|\le J,\ |n|\le M}a_{j,n} e^{i(ju+nx)} .
$$
The [finite series calculus](../../Migration/QuarterLaurent.lean) combines equal frequencies before taking norms. It proves the product rule for convolution, the derivative multiplier $in$, and the zero-mean primitive multiplier $-i/n$ for $n\ne0$, zero at $n=0$. The [archive evaluation](../../Migration/QuarterLaurentArchive.lean) proves the raw expansion and differentiates the cosine recurrence as a polynomial identity, including at the endpoints. For the time derivative of one harmonic of degree $k>0$, the recurrence gives
$$
 2^{44} k \sum_{\ell=1-k,\,3-k,\ldots,k-1} e^{i\ell u}.
$$
The integer program generates these multipliers from the recurrence and checks the displayed expression through degree $10$.

Write $V_{j,n}=in a_{j,n}$, $W_{j,n}=-n^2 a_{j,n}$, and let $L/D$ represent $\partial_\tau A+\partial_x^4 A$. Thus
$$
 L_{j,n}=n^4a_{j,n}+
      2^{45}\!\!\sum_{\substack{k>|j|,\ k\le J\\ k-j\text{ odd}}} k a_{k,n}.
$$
The [physical identity](../../Migration/QuarterLaurentResidual.lean) expresses the complete residual as a finite Laurent series. It uses the actual normalized primitive of the physical stress. The additive constant $\pi$ disappears under differentiation.

## The integer comparison

Write $*$ for ordinary two-dimensional convolution. Compute
$$
 U=2D^2(W*W)-(V*V)*(V*V).
$$
Set $P_{j,0}=0$. For all other spatial modes use the componentwise floors
$$
 P_{j,n}=\lfloor\Im U_{j,n}/n\rfloor+
             i\lfloor-\Re U_{j,n}/n\rfloor .
$$
The rounded primitive has coefficients $P/(2D^4)$. Compute the rounded residual numerator
$$
 Z=V*P-5D^2(V*V*W)-2D^4 L,
 \qquad \text{denominator }2D^5.
$$
The program keeps both spatial signs when dividing and when evaluating the final residual. Componentwise flooring need not preserve spatial conjugation. Time reflection is preserved, so only nonnegative temporal rows need to be stored. For positive indices $j,k$ the two time rows contribute at $j+k$ and $|j-k|$, with a double contribution at zero if $j=k$. The spatial products are ordinary integer polynomial products with the Laurent origin shifted to the central coefficient. No spatial product is wrapped or truncated.

The naive sum of $|\Re Z|+|\Im Z|$ divided by $2D^5$ is about $48.142$. The [norm inequalities](../../Migration/QuarterLaurentMass.lean) use the smaller majorant
$$
 c(z)=|\Re z|+|\Im z|-\tfrac12\min(|\Re z|,|\Im z|)\ \ge |z|.
$$
For $a\ge b\ge0$, this follows from $(a+b/2)^2-a^2-b^2=b(a-3b/4)\ge0$. The recorded integer $C=\sum_{j,n}2c(Z_{j,n})$ is the field **twice_majorant_numerator** in the [summary](residual_exact.json). Its contribution $C/(4D^5)$ is approximately $40.9822417721$.

Lean [checks](../../Migration/QuarterSlopeFirst.lean) the [raw numerator](../../Migration/QuarterSlopeNumerator.lean) and [proves](../../Migration/QuarterLaurentSlope.lean) the slope mass bound $\sum |V_{j,n}|/D\le321671330154237261912/D$. The [support proof](../../Migration/QuarterLaurentSupport.lean) bounds the number of possible primitive entries by $(8J+1)(8M+1)=81\cdot29577$. Each floored coordinate loses less than one integer unit. By convolution submultiplicativity the contribution of all floor errors is at most
$$
 \frac{2\cdot81\cdot29577\cdot321671330154237261912}{2D^5}
 <4\cdot10^{-61}.
$$

## Order of the norm and verification boundary

For any joint Laurent array $p$ take $b_n=\sum_j |p_{j,n}|$. The spatial coefficient at fixed $n$ has modulus bounded by $b_n$ at **every** phase. In particular the [final reduction](../../Migration/QuarterIntegerResidual.lean) proves, conditional only on the finite comparison **gridComparison**,
$$
 \sum_n\sup_{0\le\tau\le H}
       |\widehat{\mathcal R(\tau,\cdot)}(n)|
 \ \le\ \sum_n b_n\ \le\ 40.982242\ <48.
$$
Here $p$ includes the restored floor error. The same envelope works separately on every closed quarter. Taking a supremum only after summing the spatial coefficients would give a weaker test.

To repeat the external check, install Python with **python-flint** (tested with version 0.9.0) and run the following in this directory.

~~~sh
python residual_exact.py
~~~

The [script](residual_exact.py) reads the original Lean list definitions, recomputes the integer products, and compares the resulting row totals and source digest with the summary. It uses integer arithmetic throughout. Its successful run is evidence for **gridComparison**. This proposition remains an explicit premise in Lean. The declaration audit covers the Lean proofs, including the small raw slope computations, and does not certify the Python interpreter, its parser or the integer polynomial library.
