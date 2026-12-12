# First-slab contraction from one static square

The [four-window comparison](QuarterValidation.md) needs a two-point Lipschitz estimate on a ball of paths in each window. One common table of thirteen finite inequalities suffices. Only one univariate square of a polynomial with spatial frequencies through 500 is needed for this table. The calculation below gives a contraction factor
$$
 2^{-45}\cdot19574137497600 < 0.556331 < 0.56 .
$$

The [final Lean theorem](../../Migration/QuarterMomentsActual.lean) uses the table and the [integer residual comparison](QuarterIntegerResidual.md) as its two finite arithmetic hypotheses for the archived first slab. Both have external integer checks. Neither large computation has yet been certified by the Lean kernel. The conclusion concerns the first slab and does not establish separation at the terminal time.

## Norms and primitive

Use $h=2^{-45}$, $K=2048$ and the path Wiener norm
$$
 \|f\|=\sum_n \sup_{0\le t\le h} |f_n(t)|.
$$
Write $f_n^*=\sup_t|f_n(t)|$, $E(f)=\sum_n(f_n^*)^2$ and $M(f)=\sup_n f_n^*$. For angle differences use $\|d\|_*=\sum_n\max(1,n^2/K^2)d_n^*$. The [weighted derivative estimates](../../Migration/QuarterDerivativeWeight.lean) give $\|d\|\le\|d\|_*$, $\|d'\|\le K\|d\|_*$ and $\|d''\|\le K^2\|d\|_*$. Primes are spatial derivatives. These statements use the physical angle coefficients after removing the stored $1+n^2$ factor.

Let $P$ be the mean-zero primitive with symbol $-i/n$ for $n\ne0$ and zero at frequency zero. Separating $1\le|n|\le127$ and applying $2\sum_{n=1}^{127}1/n\le11$ gives
$$
 \|Pf\|\le 11 M(f)+\|f\|/128 .
$$
For any two paths $M(fg)\le M(f)\|g\|$ and $M(fg)\le(E(f)+E(g))/2$ by convolution and $2ab\le a^2+b^2$. These [harmonic estimates](../../Migration/QuarterHarmonicBound.lean) apply with no restriction on the frequency support of either factor.

The main saving comes from [integration by parts](../../Migration/QuarterPrimitiveParts.lean). The identity $P((fg)')=fg-\overline{fg}$ removes just the constant Fourier coefficient, a contraction in the Wiener norm. Thus
$$
 \|P(fg')\|\le\|f\|\|g\|+\|P(f'g)\|.
$$
Moving derivatives to the center in the two linear terms avoids bounding a high-frequency perturbation inside the primitive by its two-derivative norm alone.

## Center estimates

Let $A$ be the archived angle on a window, $V=A'$, $W=A''$, $S(A)=W^2-V^4/2$. The following [center bounds](../../Migration/QuarterCenterMoments.lean) are sufficient.

| Quantity | Upper bound | Quantity | Upper bound |
| --- | ---: | --- | ---: |
| $\|V\|$ | 965 | $\|W\|$ | 185000 |
| $\|W'\|$ | 54000000 | $\|W''\|$ | 19000000000 |
| $M(W'')$ | 110000000 | $\|V^2\|$ | 272000 |
| $E(W)$ | 61000000 | $E(V^2)$ | 91000000 |

The harmonic estimate for each square gives $\|P(S(A))\|\le1730000000$. Applying integration by parts twice to $W d''$ and once to $V^3 d'$ gives
$$
\begin{aligned}
 \|P(W d'')\|
 &\le (K\|W\|+\|W'\|+11M(W'')+\|W''\|/128)\,\|d\|_*\\
 &\le 1800000000\,\|d\|_*,\\
 \|P(V^3d')\|
 &\le \left(\|V^2\|\|V\|+
  3\left[11(E(V^2)+E(W))/2+\|V^2\|\|W\|/128\right]\right)\|d\|_*\\
 &\le 3950000000\,\|d\|_*.
\end{aligned}
$$
The factor three comes from $(V^3)'=3V^2W$. No differentiation of the perturbations beyond their two controlled spatial derivatives is used.

## Two-point estimate

Take $x,y$ in the encoded ball of radius $10^{-7}$ about $A$ and set $d=x-y$, $V_x=x'$, $W_x=x''$, $B_x=V_x^2$, with analogous definitions for $y$. Their respective distances to $V,W,V^2$ in the unweighted norm are bounded by $1/4000,1/2,1/2$. In particular $\|V_x\|\le966$, $\|W_x\|\le185001$ and $\|B_x\|\le272001$.

The [exact expansion](../../Migration/QuarterStressExpansion.lean) is
$$
 S(x)-S(y) = 2W d''-2V^3 d'+R_2 d''-\tfrac12 R_3 d',
$$
where $R_2=W_x+W_y-2W$ and $R_3=(V_x+V_y)(B_x+B_y)-4V^3$. The bounds $\|R_2\|\le1$ and $\|R_3\|\le2300$ allow the ordinary primitive estimate of norm one on the last two terms. The result is
$$
 \|P(S(x))-P(S(y))\|\le11600000000\,\|d\|_*,
 \qquad \|P(S(x))\|\le1800000000.
$$
For $N(x)=-5B_xW_x/2+V_xP(S(x))$ the [resulting Lipschitz coefficient](../../Migration/QuarterLipschitzMoments.lean) is bounded by
$$
 5\cdot966\cdot185001 K
 +\tfrac52\cdot272001 K^2
 +1800000000 K + 966\cdot11600000000
 =19574137497600 .
$$
The matched heat gain $h$ gives the contraction factor stated at the start.

## Reducing the table to integer arithmetic

Use the [joint Laurent representation](QuarterIntegerResidual.md). Let $L(f)$ be the sum of absolute values over both indices and $B(f)=\max_n\sum_j |f_{j,n}|$. The [evaluation map](../../Migration/QuarterLaurentPaths.lean) proves $\|f\|\le L(f)$ and $M(f)\le B(f)$ for any continuous time phase. For a static array $E$ is the sum of the squared moduli of its spatial coefficients. The [table](../../Migration/QuarterMomentTable.lean) uses these finite quantities.

The first six comparisons bound $L(V), L(W), L(W'), L(W''), B(V), B(W'')$ by $965,185000,54000000,19000000000,15,110000000$ respectively. Two further comparisons bound the static part $W_0$ by $E(W_0)\le52000000$ and the remainder by $L(W-W_0)\le450$. Thus
$$
 E(W)\le\tfrac{17}{16}E(W_0)+17\cdot450^2\le61000000 .
$$

For the remaining five comparisons, keep only the static row of $V$ for $|n|\le500$. Round each Cartesian component to the nearest multiple of $1/4096$, with ties away from zero. Call the result $p$. The five comparisons are
$$
 L(V-p)\le1.3,\quad L(p)\le965,\quad B(p)\le15,\quad
 L(p^2)\le268000,\quad E(p^2)\le83000000.
$$
For $\Delta=V^2-p^2$, convolution gives $\|\Delta\|\le2\cdot965\cdot1.3$ and $M(\Delta)\le2\cdot15\cdot1.3$. The [square witness estimate](../../Migration/QuarterSquareWitness.lean) therefore yields $\|V^2\|\le272000$ and
$$
 E(V^2)\le\tfrac{25}{24}E(p^2)+25\|\Delta\|M(\Delta)\le91000000.
$$

Run the [integer checker](moment_bounds.py) from this directory using standard Python.

~~~sh
python moment_bounds.py
~~~

It checks the normalized SHA-256 digest of the raw angle source, reads the integer literals and uses the modulus majorant $|\Re z|+|\Im z|-\min(|\Re z|,|\Im z|)/2$. For the modal bounds it sums the separate temporal-row maxima, which dominate the maximum of the modal sums. Each [recorded triple](moment_bounds.json) contains a numerator, denominator and integer upper bound. The row **slope_error_tenths** multiplies the slope error by ten. These external computations supply the proposed finite witnesses. The audited Lean implications apply to the actual path on every window once the finite inequalities are available.
