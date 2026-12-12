# A slope threshold for growth of the elastic energy–length product

This note gives a one-sided drift inequality for arbitrary smooth closed free elastic flows. It yields a conditional fourth-root length bound with no restriction on the number of changes of sign. The condition concerns the average slopes at the ends of large curvature lobes, or the accumulated excess of this average on increasing slices. We do not prove that every flow satisfies it.

## Normalization and results

For a physical slice let $L$ be its length, $E=\tfrac12\int k_{\rm ph}^2\,ds_{\rm ph}$, $m=\sqrt{2E/L}$, and $P=mL=\sqrt{2EL}$. Dilate the curve by $m$. Write
$$
 \int_0^P k^2\,ds=P,\qquad p=k_s,\qquad F=k_{ss}+\tfrac12 k^3,\qquad
 d=P^{-1}\int_0^P F^2\,ds,\qquad J=\int_0^P(F^2-kF/2)\,ds .
$$
The variables on the right are all in the dilated slice. In particular at a zero of curvature, $v=|p|=|(k_{\rm ph})_{s_{\rm ph}}|/m^2$.

A large lobe is a connected component of $\{k\ne0\}$ reaching $|k|>7/8$. Count the ends of such lobes with multiplicity, so a simple zero between two large lobes contributes twice. A whole circle with no zeros has no ends. There are finitely many large lobes by uniform continuity. Denote the number of their ends by $b$, and set
$$
 \mu(v)=\min(v,8\sqrt v),\quad
 Y=\left(\sum_i\mu(v_i)-\tfrac3{10} b\right)_+,\qquad
 N=\sum_{i:\,\mu(v_i)>3/10}\left(1-\frac{3}{10\mu(v_i)}\right).
$$
Thus $N$ counts only ends whose slopes exceed $3/10$, with a continuous weight that vanishes at the threshold. Arbitrarily many small lobes are allowed with no test on their slopes.

**Drift inequality.** Put $h=|k|$, $\sigma=\operatorname{sgn} k$ with $\operatorname{sgn}0=0$, $S=(p^2+k^4/4)^{1/2}$, $G=F-(k+\sigma)/4$, and
$$
 H=\int_0^P\left((h-1)^2+G^2+\mathbf 1_{\{S>64\}}S\right)\,ds .
$$
There is an absolute $c>0$ such that
$$
 \boxed{\quad J\ \ge\ c H+0.20928\,b-0.692\sum_i\mu(v_i)
       \ \ge\ c H+0.00168\,b-0.692\,Y .\quad}                    \tag{1}
$$
In particular $J\ge0$ whenever the average $\mu(v_i)$ is at most $0.30$, including the case $b=0$. The same applies with the untruncated average $b^{-1}\sum_i v_i$. All decimals here are exact rationals.

**Flow consequences.** Write $\xi(t)=\log(E(0)/E(t))$. On every smooth closed free elastic flow the following bounds hold with universal constants.
$$
 \begin{split}
 (\partial_\xi\log P)_+ &\le C\min(Y,N^{3/2}),\\
 (\partial_\xi P)_+ &\le C\min\big(Y+Y^2,\ N^{3/2}+N^3/P\big),\\
 d\le d_0 &\ \Longrightarrow\ Y\ge cP,\qquad N^6d\ge cP^4
 \end{split}                                                       \tag{2}
$$
for some absolute $d_0>0$. In addition $(\partial_\xi P)_+\le CY$ when $Y\le c_0P$ for a sufficiently small absolute $c_0$.

In particular $L(t)=O((1+t)^{1/4})$ under any of the following conditions.

* The mean end slope after truncation by $\mu$ is eventually at most $0.30$ on all sufficiently high products $P$, with the condition vacuous for $b=0$.
* For some finite $P_0>0$,
$$
       \int_{\{P>P_0,\ P_t>0\}}\min(Y,N^{3/2})\,d\xi<\infty .
$$
* More generally, this integral is finite with the integrand divided by any positive nondecreasing function $\Phi(P)$ satisfying $\int_{P_0}^\infty dr/(r\Phi(r))=\infty$. For example one can use $\Phi(P)=1+\log(1+P)$.

The first condition allows arbitrarily many very steep ends provided they are sufficiently diluted by gentle ends. The second and third allow failure of the average condition on infinitely many increasing slices. The estimates below also recover logarithmic growth rates for a sparse active count, with no cost for ends of slope at most $3/10$.

## A clipped boundary flux

Write $j=F^2-kF/2-(k^2-1)/4$, so $\int j=J$. Introduce
$$
 \alpha(S)=\min(1,8/\sqrt S),\qquad
 \chi(S)=\min(1,(S-32)_+/32).
$$
Use $\alpha(0)=1$ and $\chi/S=0$ near $S=0$. On a lobe of fixed sign define
$$
 \mathcal R=j-\tfrac12\sigma(\alpha p)' +(\chi kp/S)' .
$$
Primes without a displayed argument denote arclength derivatives. All fluxes are locally Lipschitz up to the ends. At an end $S=v$, $\alpha v=\mu(v)$, and the last flux vanishes. The inward derivative of $h$ at each end equals $v$, also for a degenerate zero. Thus on a complete lobe $I$
$$
             \int_I j=\int_I\mathcal R-\tfrac12\sum_{i\in\partial I}\mu(v_i) . \tag{3}
$$
For a lobe covering the whole circle both fluxes integrate to zero.

Set $e=k^2/2$. Where $S>0$, $S'=pF/S$ and
$$
 (kp/S)'=S-3e^2/S+kF e^2/S^3 .
$$
Completing the force square gives, almost everywhere,
$$
\begin{split}
 \mathcal R={}&(F-(k+\alpha\sigma)/4)^2
       +\alpha h^3/4-(5h^2+2\alpha h+\alpha^2)/16+1/4 \\
 &-\tfrac12\sigma\alpha'(S)p^2F/S
      +\chi(S-3e^2/S)+kF\big(\chi e^2/S^3+\chi'(S)p^2/S^2\big).
\end{split}                                                        \tag{4}
$$
The values assigned to scalar derivatives at the two corners do not matter because the derivative of $S$ vanishes almost everywhere on any level set.

With $V(h)=(h-1)^2(4h+3)/16$ we claim for some absolute $c_1>0$
$$
 \mathcal R\ge
 c_1\big((h-1)^2+G^2+\mathbf1_{\{S>64\}}S\big)
 +0.96\,\mathbf1_{\{h\le7/8\}}(G^2+V(h)).                          \tag{5}
$$

* For $S\le32$ the expression in (4) equals $G^2+V$.
* For $32<S<64$ the first line is $G^2+V$ and $\alpha'=0$. The multiplier in parentheses after $kF$ lies between $0$ and $1/32$, since $e^2/S^2+p^2/S^2=1$. When $kF<0$,
  $G^2=(|F|+(h+1)/4)^2\ge |F|$.
  As $h\le8\sqrt2$, the adverse term costs at most $0.36G^2$, and at most $0.028G^2$ for $h\le7/8$. With $x=h/\sqrt{2S}\in[0,1]$, the term $\chi S(1-3x^4)$ can be negative only for $x>3^{-1/4}>3/4$, so $h>6$. Its magnitude in that case is at most $h^2$ by $3x^4-1\le2x^2$. For $h\ge6$ we have $V(h)/h^2\ge(5/6)^2(27/16)=75/64$. A fixed positive fraction of $V$ remains.
* For $S\ge64$, using $(F-z)^2\ge F^2/2-z^2$ with $z=(k+\alpha\sigma)/4$, the first line is bounded below by $F^2/2+\alpha h^3/4-h^2/2$. The absolute value of the two terms linear in $F$ on the second line is at most $(1/4+\sqrt2/8)|F|$. Hence
$$
 \mathcal R\ge \tfrac12 F^2+
 S\big(1-x^2-3x^4+8x^3/\sqrt2\big)-(1/4+\sqrt2/8)|F|.
$$
  For $x\le1/2$ the bracket is at least $1-1/4-3/16>1/2$. For $x\ge1/2$ use $x^2+3x^4\le5x^3$. This gives $\mathcal R\ge(F^2+S)/4$, which controls the first term of (5). For $h\le7/8$, keep the full square in (4). It is at least $G^2-|G|/2$. The remaining terms are at least $S-2-|G|/2$, by $e\le1/2$ and $|F|\le |G|+1/2$. Consequently $\mathcal R\ge0.99G^2+S-27\ge0.99(G^2+V)$ there. Combining this with the previous bound proves (5).

At the two corners either adjacent formula with the chain rule gives the same value almost everywhere. This completes the proof of (5).

## Cost of an excursion from an end

Put $q=7/8$. On the part of a large lobe from an end to the first point $h=q$, orient arclength inward from that end. The square $G^2$ equals $(h''-B(h))^2$, where
$$
 B(h)=\frac{(1-h)(2h^2+2h+1)}4 .
$$
We use the functions on $0\le h\le q$
$$
 a(h)=\tfrac15(1-h/q)^2,\qquad
 \beta'(h)=2\sqrt{-a'(h)}(1-h)(7/20+7h/25),\qquad \beta(q)=0 .
$$
The estimate $a(h)\le(1-h)^2/5$ gives
$$
 \frac{V(h)-a(h)B(h)-a(h)^2/4}{(1-h)^2}
 \ge \frac{51}{400}+\frac{11h}{50}-\frac{h^2}{100}+\frac{h^3}{10}
 \ge (7/20+7h/25)^2.
$$
For the second inequality the difference is $0.005+h(0.024-0.0884h+0.1h^2)>0$ by the negative discriminant of the quadratic. Completing the squares in $h''-B(h)$ and $h'$ now yields
$$
 G^2+V(h)\ge \big(a(h)h'+\beta(h)\big)' .
$$
Indeed subtracting the derivative leaves
$(h''-B-a/2)^2-a'(h)(h')^2-\beta'(h)h'+V-aB-a^2/4$, which is nonnegative. The estimate holds without monotonicity of $h$. Integration gives
$$
 \int_{\rm end}^{h=q}(G^2+V)\,ds
 \ge -\beta(0)-v/5,\qquad
 -\beta(0)=2\sqrt{2q/5}\left[
 \frac7{20}\left(\frac23-\frac{4q}{15}\right)
 +\frac{7q}{25}\left(\frac4{15}-\frac{16q}{105}\right)\right]
 =\sqrt{\frac75}\frac{553}{3000}>0.218.                             \tag{6}
$$
The two end portions of a large lobe are disjoint. Equations (3), (5), (6) and nonnegativity of $G^2+V$ therefore leave at each end a contribution of at least
$$
 0.96(0.218-v/5)_+-\tfrac12\mu(v)
        \ge 0.20928-0.692\,\mu(v).
$$
For $v\le64$ use $\mu(v)=v$. For $v>64$, $\mu(v)>64$ and the bound follows from the second term alone.

On every remaining lobe $h\le7/8$, so directly
$$
 j=(F-k/4)^2+1/4-5k^2/16\ge (F-k/4)^2+11/1024 .
$$
Its integral dominates a fixed multiple of $\int_I(1+F^2)$. This controls the full contribution of that lobe to $H$, since
$\int_I p^2=\int_I(k^4/2-kF)\le C\int_I(1+F^2)$ and $S\le |p|+k^2/2$. On the zero set $p=0$ almost everywhere and $j=F^2+1/4$. Summing these bounds over the countably many open components and the zero set proves (1).

## Stress and the active slope count

We detail the use of (1) near low dissipation. First
$$
 P\le 32(H+Pd),\qquad |J-Pd|\le P\sqrt d/2 .
$$
In the first inequality use $1\le16(k+\sigma)^2/16=16(F-G)^2$ off the zero set and $(h-1)^2=1$ on it. Hence there is an absolute $d_0>0$ so small that $d\le d_0$ implies $Y\ge cP$ by (1).

Suppose $d\le1$. Integrating $(\chi kp/S)'$ gives
$$
                   \int S\le C P .                               \tag{7}
$$
Indeed the discarded part $(1-\chi)S$ is at most $64$, the term $3e^2/S$ is at most $3e$, and the force error is at most $|kF|/32$. In particular $\min S\le C$. Set $A=\max(1,\sqrt{\max S})$. Since $|S'|\le |F|$ almost everywhere, integration of $(S^{3/2})'$ and Cauchy–Schwarz give
$$
 A^3\le C(1+P\sqrt d),\qquad A^3\le C(1+H).                        \tag{8}
$$
For the second estimate integrate only above $\max(64,\min S)$, where $S+F^2$ is controlled by the density of $H$ up to an absolute factor, as $k^2\le2S$. The derivative estimate also holds on the zero set of the nonnegative Lipschitz function $S$.

Since $\mu(v_i)\le 8A$, we have $Y\le8AN$. For $d\le d_0$ it follows that $P\le C N(1+P\sqrt d)^{1/3}$. On closed curves $P\sqrt d\ge1/2$. In fact, with unit tangent $T$, normal $\mathcal N$, position $X$, and stress $Z=eT+p\mathcal N$, one has $Z'=F\mathcal N$. Integrating against $X-X(0)$ on the period gives $P/2\le P^2\sqrt d$. We conclude
$$
                            N^6d\ge cP^4\qquad(d\le d_0).           \tag{9}
$$

If $J<0$, then $d<1/4$ by Cauchy–Schwarz, and (1) implies $b\ge1$ and
$$
          1+H\le C Y\le C N(1+H)^{1/3}.
$$
Consequently $({-J})_+\le C\min(Y,N^{3/2})$ by (1), (8). This uses the strictly positive remaining cost per large end, so the estimate is valid even when the weighted count is less than one.

## Integration along the flow

For the free elastic velocity $-F_{\rm ph}\mathcal N$, the usual evolution formulas give
$$
 E_t=-m^5 P d,\qquad L_t=m^3\int kF,\qquad
 P_t=-m^4 J,\qquad \xi_t=2m^4d,\qquad P_\xi=-J/(2d).
$$
The virial bound above ensures $d>0$. When $d>d_0$, the bounds in (2) follow directly from the estimate for $({-J})_+$ and $P\ge2\pi$ by total absolute curvature. When $d\le d_0$,
$$
 (P_\xi)_+\le P/(4\sqrt d)\le C\min(P^2,N^3/P)
$$
by the virial bound and (9). Here $Y\ge cP$, and $N^{3/2}\ge cP$ by (9). These inequalities prove all parts of (2). The end counts and sums are measurable along a smooth flow. For instance, fix a countable dense ordered list of material points and select the first point with $h>7/8$ in each component. Membership in the same component is a Borel test by taking the minimum of $h$ on each of the two connecting arcs. Distances in the fixed material coordinate to the nearest zero in either direction are Borel by the analogous test on arcs of rational length. Evaluating $v$ there and summing gives the stated observables, with the case of no zero handled separately.

For the general integral criterion, apply the chain rule to the increasing function $\int_{P_0}^P dr/(r\Phi(r))$ above the threshold, extended as zero below it. A nondecreasing $\Phi$ has at most countably many discontinuities, and $P_t=0$ almost everywhere on each of the corresponding level sets. The positive variation of this function is bounded by (2), hence $P$ stays bounded. The mean slope criterion follows immediately from (1) by the same threshold argument.

For completeness, the length consequence uses only the secant estimate
$$
    |L(t)-L(s)|^2\le(t-s)\big(E(s)^2-E(t)^2\big)
$$
from $L_t^2\le-2EE_t$. If $L(t)>2L(0)$, take the last $s\le t$ with $L(s)=L(t)/2$. Then $L(t)^4\le4tP(s)^4$, proving the fourth-root bound. This also shows that each estimate on $P$ gives a length estimate.

For example, suppose $N\le B P^\lambda$ on all late increasing slices with $P>P_0$, for some $0\le\lambda<2/3$. By (2), $P^{1-3\lambda/2}\le C(1+\xi)$. Since $P\ge2\pi$, $1/E\le L/(2\pi^2)$ and the secant bound gives $\xi\le C+\tfrac12\log(1+t)$. Thus
$$
 L(t)\le C(1+t)^{1/4}(1+\log(2+t))^{1/(1-3\lambda/2)} .
$$
At the critical rate $N\le BP^{2/3}$, (9) gives a uniform positive lower bound for $d$ on the specified slices. Conversely any sequence with $d\to0$ must have $N/P^{2/3}\to\infty$. These count consequences refine the earlier curvature-reversal criteria by excluding every low-slope endpoint, including endpoints shared by successive large lobes. They do not exclude a sustained excess of steep endpoints on one trajectory.
