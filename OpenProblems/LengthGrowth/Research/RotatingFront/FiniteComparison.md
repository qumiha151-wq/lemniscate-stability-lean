# One comparison for the finite part of the rotating profile

The main Lean result is [Certificate.profile_exists](../../LengthGrowth/ActualFlow/ShortRealization.lean).
It turns a continuous trial with local derivative and row tests into a full-line solution.
[Certificate.signed_profile](../../LengthGrowth/ActualFlow/ShortSigns.lean) also locates the three simple zeros of its curvature.
The global ODE solution, the two forward estimates, all 64 scalar updates, the endpoint tests on the specified dyadic data and the matching at infinity are included in the proof.
A remaining input is an actual trial satisfying the tests. This note concerns the spatial profile in the length-growth argument. The geometric evolution requires additional estimates.

## Global existence before the comparison

For $y=(k,p,F,G,\omega)$ write $f(y)=(p,F-k^3/2,kG+\omega,1/2-kF,0)$.
The useful quantity is

$$
 E=1+k^4/4+p^2+F^2+G^2+\omega^2,\qquad E'=2pF+2F\omega+G.
$$

Both cubic contributions cancel, so $|E'|\le 2E$. The same estimate holds for a smooth scalar cutoff of the field between zero and one. On any prescribed compact interval the energy bound puts the solution strictly inside a large cutoff. Uniqueness identifies the resulting solutions on their overlaps. [ShortExistence](../../LengthGrowth/ActualFlow/ShortExistence.lean) therefore defines the exact trajectories for arbitrary initial data without a numerical continuation hypothesis.

## A single error estimate

Use $R=3/10^8$, a nominal path $Y$ and a two-column response $W$. Only their continuity is required at a join. Start $y_v$ at $Y(0)+W(0)v$ for $|v|\le R$. Constancy of the fifth coordinate gives

$$
 y_v-Y=Wv+(e_v,0),\qquad
 e_v'=A_Ye_v+b+Bv+N_Y(y_v-Y).
$$

Here $A_Y$ is the leading four by four block of $Df(Y)$, and $b,B$ are the first four rows of $f(Y)-Y'$ and $Df(Y)W-W'$. The tests on each open interval are
$|Y_1|\le12/5$, $\|W\|\le Z$, $|b|+R\|B\|\le\varepsilon$ and the row bounds of [ShortShooting, section 4](ShortShooting.md).
Throughout this note the first coordinate is curvature. The code numbers it zero.
Inside $|d|,|\tilde d|\le r\le1/10$ the explicit quadratic and cubic terms obey

$$
 |N_Y(d)-N_Y(\tilde d)|\le 8r |d-\tilde d|.
$$

Take a weight $w=1$ for one trajectory, or $w=|v-u|/R$ for a difference of distinct trajectories. For either error $h$, the same ceiling $\rho(h)\le Dw$ gives a forcing bound
$(\varepsilon+8(ZR+D)^2)w$. For a pair, first apply the individual bound to both paths. Then the difference of their increments is bounded by $(ZR+D)w$. No second derivative in the shooting parameters is used.

Before arclength 14, $\rho$ is Euclidean. Afterwards it is the supremum of $e^{-a u}|e^{Au}h|$ over $u\ge0$, with $A$ and $a$ as in [RealPlanes](RealPlanes.md).
The late comparison propagates each fixed observation time and coordinate separately. Taking the supremum at the end avoids differentiating a maximum. The two comparison constants are $C=2,6$. The incoming error is multiplied by six only at mesh node 30.

On each interval of length $\ell$ the scalar check in [ShortBudget](../../LengthGrowth/ActualFlow/ShortBudget.lean) is

$$
 e^{\mu\ell}\left(I+C\ell(\varepsilon+8(ZR+D)^2)\right)<D<10^{-9}.
$$

Here $I$ is the incoming bound. The table uses $e^x\le (1-x/64)^{-64}$ with $x=\mu\ell<64$, obtained from $e^{-x/64}\ge 1-x/64$. This differs slightly from the majorant in the earlier note. Multiplying the strict inequality by $w$ excludes the first contact on any prefix of the interval. [ShortPassage](../../LengthGrowth/ActualFlow/ShortPassage.lean) applies this argument to all intervals. The last ceiling is $4.631284252713540920647502072534\cdot10^{-10}$.

The result gives the terminal Lipschitz constant $10^{-9}/R=1/30$. It also gives $|y_v-Y|\le 61/10^9$ on the entire finite interval. The dyadic terminal values in [ShortLast](../../LengthGrowth/ActualFlow/ShortLast.lean) obey all five endpoint inequalities. Together with the previous tail theorem this proves exponential convergence for the selected trajectory. Signs of curvature or its derivative on the pieces, plus the value at $21/8$, imply exactly three simple zeros $-r,0,r$ with $5/2<r<21/8$.

## Reproducing the data

Run `python short_inputs.py` in this directory with standard Python 3.
The script generates the trials, checks interval signs, recomputes each defect by two independent integer formulas and compares the 64 rows and 15 endpoint coordinates with the Lean sources. For a scaled integer defect $P$ of degree at most 168, the coefficient at degree 168 in $P(X)X^{168}P(1/X)$ is the sum of its squared coefficients. Signed evaluation at $2^{832}$ extracts the same middle digit as direct convolution. Cauchy–Schwarz supplies the factors $169$ for one component and $338$ for a two-entry row before the square root. This replaces the direct absolute-sum defect estimates of the earlier script.

The script is an external reproducibility check. In particular it does not serve as an axiom in Lean. A formal instantiation still has to connect the integer coefficients of the individual pieces to the continuous trial, its joins, its row and residual tests and its endpoint data.
