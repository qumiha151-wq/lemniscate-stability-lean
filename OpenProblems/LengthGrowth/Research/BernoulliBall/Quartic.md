# A bound on the fourth and higher terms at the Bernoulli profile

Use the mean on a period of length $2\pi$. Write $K=B'$ for the reference curvature, $\mathcal A$ for the zero-mean primitive after removing the mean, and $h$ for a real mean-zero $H^2$ function. Set
$$
 R=\|h\|_2,\quad H=(h^2-R^2)/2,\quad P=\mathcal A(Kh'),\quad B_0=Kh-P.
$$
Let $x_j$ be the norm of the projection of $h$ onto the pair $\sqrt2\cos(jx),\sqrt2\sin(jx)$. Use
$$
 W=\sum_{j\ge1}w_jx_j^2,\quad
 (w_1,\ldots,w_7)=(45,15,23,87,266,660,1300),\qquad
 w_j=13j^4/20\quad(j\ge8).
$$
For $R\le0.325$ the estimate is
$$
 \begin{aligned}
 Q_4&=\langle h''(h^3-R^2h/2)+2KPh^3+3K^2h^2H\rangle,\\
 Q_5&=\langle h^4P/2+2Kh^3H\rangle,\qquad Q_6=\langle h^4H/2\rangle,\\
 Q_4+Q_5+Q_6&\ \ge -2.467 R^2W\ \ge -0.262W .                      \tag{1}
 \end{aligned}
$$
The estimate does not require phase or closure constraints. All calculations may first be made for finite Fourier sums and extended by $H^2$ convergence. The companion [exact rational check](check_quartic_bound.py) verifies the finite sums and decimal bounds.

## One convolution estimate

Write $d_i=\widehat h(i)$ for the complex Fourier coefficients. Then $|d_{-i}|=|d_i|$, $d_0=0$, $\sum |d_i|^2=R^2$ and $\sum w_{|i|}|d_i|^2=W$. Define the nonnegative scalars
$$
 (v_0,\ldots,v_9)=(0,1,2,4,6,25,25,12,7,6),\qquad v_s=4\quad(s\ge10).
$$
For $i,j\ne0$ assign the weight
$$
 b_{ij}=(w_{|i|}+w_{|j|})\frac{v_{|i+j|}}{v_{|i+j|}+v_{|i-j|}} .
$$
The two weights $b_{ij},b_{i,-j}$ sum to $w_{|i|}+w_{|j|}$. Thus
$\sum_{i,j\ne0}b_{ij}|d_i d_j|^2=WR^2$ exactly. Apply Cauchy–Schwarz with these weights to each nonzero output frequency $t=i+j$. By Parseval,
$$
 -\langle h'' h^3\rangle=\tfrac34\|(h^2)'\|_2^2
 \le WR^2 \sup_{t\ge1} D_t,\qquad
 D_t=\frac{3t^2}4\sum_{i\in\mathbb Z\setminus\{0,t\}}
 \frac{1+v_{|2i-t|}/v_t}{w_{|i|}+w_{|t-i|}} .                        \tag{2}
$$
We have $D_t<1.522$. For $1\le t\le23$ take the terms $-10\le i\le t+10$. The two tails of the sum before multiplication by $3t^2/4$ are bounded together by
$$
 \frac{2(1+4/v_t)}{3(13/20)(t+10)^3}
$$
by integration of the decreasing fourth-power tail. The resulting upper bounds for $1000D_t$, rounded up in order, are
$$
 1378,1328,1314,1423,1522,1500,1516,1418,1431,1361,1359,1101,
 1123,935,966,820,848,730,754,656,675,593,611 .
$$
For $t\ge24$ use $w_j\ge3j^4/5-150$. The denominator is at least $3t^4/40-300\ge t^4/14$ by convexity. In the numerator use a baseline of $2$. For the $t-1$ interior indices the denominator bound suffices. For the two exterior tails use $w_{t+n}\ge(13/20)(t+n)^4$ and integrate from $n=0$. The excess above the baseline occurs at most twice per value of $|2i-t|$, with $\sum_{s\ge0}(v_s/4-1)_+=57/4$. Consequently
$$
 D_t\le \frac34\left(\frac{28}{t}+\frac4{3(13/20)t}
                +\frac{28}{t^2}\frac{57}4\right)<1.46 .
$$

## A primitive with a centered kernel

The reference bounds used below are
$$
 K'(x+\pi)^2=K'(x)^2,\qquad \|K'\|_2<1.71,\qquad
 |K(x)|\le 2.51.                               \tag{3}
$$
For the phase with
$K=-\sum_{j\ge1,\ j\ {\rm odd}}6(-1)^{(j-1)/2}\sin(jx)/\cosh(j\pi/2)$,
put $q=0.208>e^{-\pi/2}$, as follows by the Taylor lower bound of order ten for $e^{3.1415/2}$. The first amplitude is below $12q/(1+q^2)<2.393$, and the sum of the remaining amplitudes is below $12q^3/(1-q^2)<0.113$. Thus $|K|<2.51$. By Parseval, $2\|K'\|_2^2\le2.393^2+(36q^3)^2/(1-25q^4/9)$, proving (3). A phase translation of the reference is harmless since the norms and all integrals are translation invariant under simultaneous translation of $h$.

Let $L(u)=\pi-u$ on $0<u<2\pi$, extended periodically. Convolution against $L$ with normalized measure gives $\mathcal A$. In particular
$$
 B_0(x)=\langle Kh\rangle+\mathcal A(K'h)(x)
       =\left\langle \big(K(y)+L(x-y)K'(y)\big)h(y)\right\rangle_y .
$$
The mean of the kernel in parentheses is $K(x)$ because $\mathcal A K'=K-\langle K\rangle$. Its variance is exactly
$$
 \left\langle L(x-y)^2 K'(y)^2\right\rangle_y .
$$
Indeed the cross term is $\mathcal A((K^2)')(x)=K(x)^2-\langle K^2\rangle$. Since $\langle h\rangle=0$, the variance controls the square of the functional norm. Averaging the kernel square under $y\mapsto y+\pi$ uses $L(u)^2+L(u+\pi)^2\le\pi^2$ almost everywhere and (3), giving
$$
                     |B_0(x)|\le \pi\|K'\|_2 R/\sqrt2\le3.80 R .       \tag{4}
$$

## Completing two squares

Put $a=Kh$, $c=h^2$, $r=R^2$, $z=2B_0+r$. The integrand other than the term with $h''$ equals
$$
 h^2\left[
 \tfrac72\left(a-\frac{z-3c/2}{7}\right)^2+
 \tfrac5{56}\left(c-\frac z5\right)^2-
 \tfrac3{40}z^2-\tfrac32 r K^2
 \right].
$$
By (3), (4) and $R\le0.325$,
$$
 \tfrac3{40}z^2+\tfrac32 rK^2
 \le \left[\tfrac3{40}(7.60+0.325)^2+\tfrac32(2.51)^2\right]R^2
 \le 14.17 R^2 .
$$
The derivative term includes the positive contribution $R^2\|h'\|_2^2/2$. Discarding it, integrating the lower bound and using (2) gives
$$
 Q_4+Q_5+Q_6\ge-1.522R^2 W-14.17 R^4
 \ge-(1.522+14.17/15)R^2 W .
$$
This proves (1) because $W\ge15R^2$.
