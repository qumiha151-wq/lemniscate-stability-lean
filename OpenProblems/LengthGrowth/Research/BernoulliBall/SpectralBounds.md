# A quadratic form and a cubic form at the Bernoulli lemniscate

Use the [curvature test](BernoulliBall.md), normalized integration, and the primitive $\mathcal A$ which kills the constant. Write $h=k-K$, $R=\|h\|_2$, $P=\mathcal A(Kh')$, $H=(h^2-R^2)/2$, with real mean-zero $h$. The reference angle $B$ has mean zero and $K=B'$. Use the phase in [the entry estimate](Initial.md). Set
$$
 W=\sum_{i\ne0}w_{|i|}|\widehat h(i)|^2,\qquad
 (w_1,\ldots,w_7)=(45,15,23,87,266,660,1300),\quad
 w_j=13j^4/20\quad(j\ge8).
$$
When $R\le0.325$, $\langle K'h\rangle=0$ and $\langle e^{\mathrm i(B+\mathcal A h)}\rangle=0$, we claim
$$
\begin{aligned}
 Q_2&=\left\langle (h'')^2+h''(\tfrac32K^2h+KP)
                +\tfrac{16}9K^3Ph+\tfrac5{18}K^4H\right\rangle\ge W,\\
 Q_3&=\left\langle h''(2Kh^2+hP-KR^2/2)
                 +\tfrac89K^3(h^3-R^2h)+3K^2Ph^2\right\rangle,
                   \qquad |Q_3|\le 2.10RW.                         \tag{1}
\end{aligned}
$$
The estimates use finite algebra on a single profile. [The reproducible arithmetic](modes.py) uses integers and rational numbers. Run it with Python 3 without optimization so the assertions are active. No solutions of an evolution or shooting equation are sampled. The computations below are part of the written proof and have not all been translated to Lean.

## Four harmonics of the reference

Write $\widehat{\bar K}(m)=\mathrm i a_m$ with $a_{-m}=-a_m$, and
$$
 (a_1,a_3,a_5,a_7)=(1.19561045,-0.05389540,0.00232922,-0.00010065).
$$
All remaining coefficients vanish. Write $a^{*q}$ for discrete convolution powers. For the exact reference the four entries are obtained from $3(-1)^{(m-1)/2}/\cosh(m\pi/2)$ to within $5.1\cdot10^{-9}$. These bounds follow by the exponential series through degree 60 with geometric remainder using $3.14159265358979<\pi<3.14159265358980$. The omitted positive indices from 9 on cost at most $6e^{-m\pi/2}$ each. Summing both signs gives
$$
 \sum|\widehat{K-\bar K}|<10^{-5},\qquad
 \sum(1+|m|)|\widehat{K-\bar K}(m)|<10^{-4}.
$$
The corresponding norms of either reference are at most $2.51,5.26$. For input frequency $j$, the primitive in $P$ multiplies the term with shift $m$ by
$$
 d(j,m)=j/(j+m)\quad(j+m\ne0),\qquad d(j,-j)=0.
$$
Thus $|d(j,m)|\le1+|m|$, $\|P\|_2\le5.26 R$ and $\|P-\bar P\|_2\le10^{-4}R$.

Replacing $K,P$ by their barred versions costs at most $0.001W$ in the quadratic form and $0.001RW$ in the cubic. Here are details for checking the slack. Use $R\le\sqrt{W/15}$, $\|h''\|_2\le2\sqrt W$ and $\|h\|_\infty\le\sqrt W$ by $\sum_{j\ne0}1/w_{|j|}<1$. With $\epsilon=10^{-5}$, $b=2.51$, $p=5.26$, upper bounds on the two costs divided by $\epsilon$ are respectively
$$
 \|h''\|_2 R(3b+p+10b)
 + R^2\left[\tfrac{16}9(3b^2p+10b^3)+\tfrac{10}9 b^3\right],
$$
$$
 \|h''\|_2(12\|h\|_\infty R+R^2/2)
 +\tfrac83 b^2(\|h\|_\infty R^2+R^3)
 +3(2bp+10b^2)\|h\|_\infty R^2 .
$$

## The three low directions

Let $S,C$ be the trigonometric polynomials obtained by taking the degree 20 Taylor polynomials of $\sin,\cos$ at $\bar B=\mathcal A\bar K$, retaining frequencies $1$ through $10$ of both signs, and rounding the complex coefficients to the nearest $10^{-7}$. They are real and even. The script checks the discarded nonconstant Laurent coefficients have absolute sum below $0.00005$ for each polynomial. The Taylor error is below $10^{-9}$ since $\|\bar B\|_\infty<2.44$. Thus the errors relative to $\sin B,\cos B$, modulo constants, have $L^2$ norm below $0.0001$ each.

Write $V=\|\mathcal A h\|_2^2$. Closure for the curve and reference and $|e^{\mathrm i y}-1-\mathrm i y|\le y^2/2$ give
$$
 \langle S\,\mathcal A h\rangle^2+\langle C\,\mathcal A h\rangle^2
             \le (V/2+\sqrt2\,10^{-4}\sqrt V)^2 .                    \tag{2}
$$
We need $V\le0.30R^2$. Use the orthonormal real basis $\sqrt2\cos jx,\sqrt2\sin jx$. For the first cosine coefficient of $h$, phase orthogonality gives a bound $(0.231+0.0001)R/1.69<0.14R$ by the first harmonic and tail of $\bar K'$. The first cosine coefficient of $S$ is greater than $0.74$ and its tail after applying $\mathcal A$ has norm below $0.096$. Hence the absolute first sine coefficient of $h$ is at most $(0.0961R+V/2)/0.74$. All other modes of the primitive cost at most $1/4$ in squared norm. For $R>0$, writing $u=V/R^2\le1$ gives
$$
 u\le \tfrac14+\tfrac34\left[0.14^2+
                  \left(\frac{0.0961+0.1625u}{0.74}\right)^2\right].
$$
Inserting first $1$ and then $0.36$ for $u$ on the right gives $u<0.36$ and then $u<0.30$. The case $R=0$ is immediate.

Consequently the following correction is nonpositive on every admissible $h$:
$$
 J=100\langle\bar K'h\rangle^2
 +160\langle S\,\mathcal A h\rangle^2+450\langle C\,\mathcal A h\rangle^2
 -4V-0.01R^2 .
$$
Indeed $|\langle\bar K'h\rangle|\le10^{-4}R$. In (2) use $(a+b)^2\le1.01a^2+101b^2$ and $V\le0.30(0.325)^2$.

## The quadratic form on all frequencies

For the finite span of modes $1,\ldots,40$, the exact check gives $\bar Q_2+J\ge1.03 W$ without any constraints. To reproduce the four matrices, for complex modes $i,j$ put $m=-i-j$. The lower order part before symmetrizing is
$$
 i^2\left(\tfrac32 a^{*2}_m+\sum_l a_l a_{m-l}d(j,l)\right)
 +\tfrac{16}9\sum_l a_l a^{*3}_{m-l}d(j,l)
 +\tfrac5{36}\left(a^{*4}_m-\mathbf 1_{m=0}a^{*4}_0\right).
$$
Here the indices $i,j,l$ are integers. Symmetrize in $i,j$ to obtain $M(i,j)$. On the real cosine and sine bases use $M(i,-j)\pm M(i,j)$ respectively, plus the diagonal $i^4$ and $J$. Parity of frequency separates each basis into two blocks. All 20 successive pivots in each block after subtracting $1.03W$ are positive by rational elimination.

Split $h=h_l+h_u$ at frequency 40 and let $X,Y$ be the square roots of the two parts of $W$. All rank-one terms of $J$ are supported in the lower block. The derivative terms other than $(h'')^2$ couple frequencies at distance at most 14 with coefficient operator norm at most $1.5b^2+bp<23$. The other terms in $\bar Q_2$ couple frequencies at distance at most 28 with norm at most $(16/9)b^3p+(5/18)b^4<160$. A projection to frequencies $\ge n\ge8$ costs at most $1.25/n^2$ from the weighted norm to $L^2$, or $1.25$ with two derivatives. The mixed terms are therefore bounded in absolute value by
$$
 1.25^2[23(27^{-2}+41^{-2})+320/(13^2\,41^2)]XY<0.08XY.
$$
On the upper block the diagonal leading term is $20Y^2/13$. The cost is at most $1.25^2(23/41^2+165/41^4)Y^2$, including the negative terms of $J$. Thus
$$
 \bar Q_2+J\ge1.03X^2+1.50Y^2-0.08XY\ge1.02W .
$$
Removing $J$ and the reference approximation gives the first estimate of (1).

## The cubic form by a single matrix estimate

For nonzero signed indices $i,j,k$ put $m=-i-j-k$, $D=i^2+j^2+k^2$. After extracting the imaginary unit, the symmetric coefficient of the cubic polynomial is
$$
 C_{ijk}=-\tfrac23 a_m D-\tfrac89a^{*3}_m+
 \sum_{x\in(i,j,k)}
 \left[-\tfrac16a_m d(x,m)(D-x^2)
 +\mathbf1_{x=-m}(\tfrac16 a_m x^2+\tfrac8{27}a^{*3}_m)
 -\sum_l a_l a^{*2}_{m-l}d(x,l)\right].
$$
The outer sum has three terms even for repeated indices. This follows by symmetrizing the three factors of $h$. The indicator accounts for the two subtractions involving $R^2$.

Abbreviate $w_{|i|}$ to $w_i$. Allocate the coefficient to the weighted pair $i,j$ in proportion to $w_iw_j$. The three cyclic shares add to one. Therefore
$$
 |\bar Q_3|\le \|\mathcal B\|_{2\to2}\,RW,\qquad
 \mathcal B_{i,(j,k)}=\frac{3\sqrt{w_iw_j}\,C_{ijk}}{w_iw_j+w_jw_k+w_kw_i}.
$$
Indeed the two vectors paired by this matrix have entries $\sqrt{w_i}\widehat h(i)$ and $\sqrt{w_j}\widehat h(j)\widehat h(k)$ and norms $\sqrt W$ and $R\sqrt W$. The calculation is valid first for finite Fourier series, then by $H^2$ convergence.

Keep all columns $0<|j|,|k|\le N=64$. Each column has at most 22 entries because $m$ is odd with $|m|\le21$. Truncate each entry toward zero to a multiple of $10^{-7}$ using integer square roots. The error in operator norm is at most the Frobenius bound $128\sqrt{22}\cdot10^{-7}<0.000061$. For the rounded matrix $B_*$ the script checks a positive vector $r$ satisfying $|B_*B_*^T|r\le2.05^2r$ entrywise. The vector is obtained by iterating the absolute Gram matrix in integer units starting from ones, replacing any zero by one. The row sum estimate after diagonal conjugation bounds $\|B_*\|$ by $2.05$.

For the remaining columns let $M\ge L$ be the largest two absolute indices. Then $M>N$, $L\ge(M-|m|)/2>8$. Set
$$
 u_m=|a_m|(\tfrac23+(1+|m|)/3+\tfrac16),\qquad
 v_m=\tfrac{16}9|a^{*3}_m|+3\sum_l |a_l a^{*2}_{m-l}|(1+|l|).
$$
We have $|C_{ijk}|\le u_m D+v_m$. The largest weights are $w_M,w_L$. The denominator of the matrix entry is at least $w_Mw_L$, and the numerator weight $\sqrt{w_iw_j}$ is at most $\sqrt{w_Mw_L}$. Since $D\le M^2+2L^2$, the entry is bounded by
$$
 \frac{60}{13M^2}\left(u_m+\frac{v_m}{N^2}\right)
                 \left(2+\frac{4N^2}{(N-|m|)^2}\right).
$$
At fixed $m$ different rows have disjoint column supports. Each row has at most one $k$ per $j$, with $\sum_{j\ne0}\max(N,|j|)^{-4}\le 8/(3N^3)$. The sum over $m$ of the products in parentheses is below 27 by the rational check. Summing operator norms gives a tail bound $(60/13)27\sqrt{8/(3N^3)}<0.398$. The column sets are disjoint, so
$$
 \|\mathcal B\|\le \sqrt{2.051^2+0.398^2}<2.09.
$$
The reference error now gives (1).
