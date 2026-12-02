# Long time windows near stationary profiles at large length–energy records

The space-time compactness and the rigidity of the curvature zeros in this note are written proofs. The companion Lean module treats the separate material energy identity and a finite-sum inequality in the wave-formation argument. [Wave formation and energy transport](WaveFormationDissipation.md)

Write $F=k_{ss}+k^3/2$, $D=\int F^2\,ds$, $Y=\int F_{ss}^2\,ds$, $M=\|k\|_\infty$, $E=\frac12\int k^2\,ds$ and $U=EL$ for a smooth, closed, normal free elastic flow. Time and length in the first proposition refer to a fixed parabolic rescaling of the flow. The result describes genuine space–time limits on one trajectory if that trajectory has unbounded $U$. The unconditional bound $L(t)=O(t^{1/4})$ and the existence of a counterexample remain open.

## A logarithmic window

**Proposition.** Fix $K>0$. Suppose $L(0)\ge2$, $M(0)\le K$, and $D(0)=\delta>0$. For sufficiently small $\delta$ depending only on $K$, one can take $T=c_K\log(1/\delta)$ so that
$$
 \sup_{0\le t\le T}D(t)+\int_0^T Y(t)\,dt\le 2\sqrt\delta.
$$
On this window the following four suprema tend to zero uniformly as $\delta\downarrow0$, independently of the period and of the total bending energy:
$$
 \|X(t,\cdot)-X(0,\cdot)\|_\infty,\quad
 \|T_{\rm tan}(t,\cdot)-T_{\rm tan}(0,\cdot)\|_\infty,\quad
 \|\log(ds_t/ds_0)\|_\infty,\quad
 \|k(t,\cdot)-k(0,\cdot)\|_\infty .
$$
The comparisons use the same material labels. The third quantity refers to the pointwise ratio of arclength densities. All constants below can depend on $K$ alone.

**Proof.** On the initial bootstrap interval impose $M\le K+1$, $D\le1$ and $1/2\le ds_t/ds_0\le2$, so $L(t)\ge1$. On the unit arclength interval starting at any $s$ use
$$
 k(s+1)-k(s)=k_s(s)+\int_0^1(1-r)k_{ss}(s+r)\,dr .
$$
By $k_{ss}=F-k^3/2$, this gives $\|k_s\|_\infty\le2M+\sqrt D+M^3/2$. The force evolution inequality already established for closed flows is
$$
 D'+Y\le(36M^4+8\|k_s\|_\infty^2)D\le C_K D .
$$
For $0\le t\le T$ put $B(t)=\delta e^{C_Kt}$. Grönwall gives $D(t)\le B(t)$ and direct integration gives $\int_0^tY\le B(t)$. [Force identity and differential inequality](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/c4c2244a8ec1384967167fa5949626fba360efc3/OpenProblems/LengthGrowth/Research/ForcePersistence/ForceDissipationPersistence.md)

Choose a point where $F^2\le D/L$. Integrating $(F^2)_s$ and using $\int F_s^2=-\int FF_{ss}\le\sqrt{DY}$ gives
$$
 \|F\|_\infty\le\sqrt{D/L}+\sqrt2 D^{3/8}Y^{1/8}.
$$
Since $F_s$ vanishes somewhere, integrating $(F_s^2)_s$ similarly gives $\|F_s\|_\infty\le\sqrt2 D^{1/8}Y^{3/8}$. Hölder's inequality in time implies
$$
 \int_0^t\|F\|_\infty\le (t+\sqrt2\,t^{7/8})\sqrt{B(t)},\qquad
 \int_0^t\|F_s\|_\infty\le\sqrt2\,t^{5/8}\sqrt{B(t)} .
$$
The normal flow, tangent and line-element evolution have speed magnitudes $|F|$, $|F_s|$ and $|kF|$, the last for the logarithmic line element. This proves the first three uniform estimates under the bootstrap assumptions.

For the remaining estimate integrate $k_t=-F_{ss}-k^2F$ in the fixed space $L^2(ds_0)$. The line-element bounds and Cauchy–Schwarz in time imply
$$
 \|k(t)-k(0)\|_{L^2(ds_0)}
 \le C_K(\sqrt t+t)\sqrt{B(t)}=:\eta(t).
$$
In initial arclength the difference $h=k(t)-k(0)$ has Lipschitz constant $\le 3(2(K+1)+1+(K+1)^3/2)$. For any $0<\ell\le1$, averaging over the initial arc of length $\ell$ from a proposed point gives $|h|\le\eta(t)/\sqrt\ell+C_K\ell$. For $0<\eta(t)\le1$ choose $\ell=\eta(t)^{2/3}$ to obtain $\|h\|_\infty\le C_K\eta(t)^{2/3}$. If $\eta(t)=0$ this also follows by continuity.

Take $c_K=(2(1+C_K))^{-1}$, with $C_K$ the coefficient in the differential inequality. Then $B(T)\le\sqrt\delta$, and all the displayed error bounds vanish uniformly on $[0,T]$ since powers of $\log(1/\delta)$ are dominated by positive powers of $\delta$. For small $\delta$ the estimates give the strict improvements $M<K+1$, $D<1$ and $1/2<ds_t/ds_0<2$. A first-exit argument on the smooth compact immersion closes the bootstrap. This proves the proposition.

## Curvature gradients and the location of new zeros

Write $u$ for initial arclength and $g=ds_t/ds_0$. The same material comparison controls the physical arclength derivative $p(t,u)=k_s(t,u)$. Let $P_K=2(K+1)+1+(K+1)^3/2$. On $0<h\le1/2$ the time-$t$ length of the material segment $[u,u+h]$ is at most $2h$. By integration of $p_s=F-k^3/2$, every value of $p$ on that segment is within
$$
 \sqrt{2h B(T)}+(K+1)^3h
$$
of $p(t,u)$. The same bound holds at the initial time. Since $\partial_u k=g p$, the material difference quotient of $k(t,\cdot)$ differs from $p(t,u)$ by at most $P_K\|g-1\|_\infty+\sqrt{2h B(T)}+(K+1)^3h$. Thus, writing $\epsilon=\sup_{t\in[0,T]}\|k(t)-k(0)\|_\infty$ and $\gamma=\sup_{t\in[0,T]}\|g-1\|_\infty$,
$$
 \sup_{t,u}|p(t,u)-p(0,u)|\le 2\epsilon/h+P_K\gamma
              +2\sqrt{2hB(T)}+2(K+1)^3h .
$$
For sufficiently small $\delta$, take $h=\sqrt{\epsilon+\delta}$. This proves uniform convergence to zero. In particular $\sqrt{p^2+k^4/4}$ changes by $o(1)$ uniformly throughout the window.

Any double curvature zero in this window must therefore occur at a material label where the initial $\sqrt{p^2+k^4/4}$ is $o(1)$. On a closed material subarc where the initial value of this quantity is bounded below independently of $\delta$ and the initial curvature stays bounded away from zero at the two endpoints, all zeros remain simple and their number is constant throughout the window for sufficiently small $\delta$. Indeed the endpoints retain their signs and the implicit function theorem applies at each interior zero. At each time there are finitely many such zeros by compactness and simplicity. Compactness also prevents new zeros from entering away from these local graphs at nearby times.

On the whole curve, a lobe tracked continuously from a birth at zero length satisfies $\theta(t)=\int_{I(t)}|k|\,ds\le2\int_0^T\|F_s\|_\infty\,dv\le2\sqrt2 T^{5/8}\sqrt{B(T)}$ as long as it remains a single lobe with moving zero endpoints. The bound tends to zero. This follows from the angular flux formula and applies irrespective of how quickly the two zeros move. It leaves room for existing angular mass to become visible at a merger. [Signed angular flux](WaveFormationDissipation.md)

## Eternal pointed limits on a single orbit

Let $t_j$ be positive times on one global flow with $U'(t_j)\ge0$ and $U_j=U(t_j)\to\infty$. Such times exist at first hits if $U$ is unbounded. Put $E_j=E(t_j)$ and dilate space by $\lambda_j=E_jU_j^{-1/3}$ and time by $\lambda_j^4$. The existing bounds $D_j L_j^2\le 2E_j^3$ and $M_j^6\le 2^{24}E_j D_j$ give in these new units
$$
 L_j^*=U_j^{2/3},\qquad E_j^*=U_j^{1/3},\qquad
 M_j^*\le 2^{25/6},\qquad D_j^*\le 2U_j^{-1/3}.
$$
The proposition gives a scaled forward window of length at least $c\log U_j$ for all sufficiently large $j$. Throughout that entire window the material curvature, positions, tangent directions and arclength density agree with their respective initial values up to errors tending to zero. Its total dissipation also tends to zero since $\int_0^{T_j}D^*\,dt\le T_j\sqrt{D_j^*}$. Consequently $E^*(t)/E^*(0)$ and $L^*(t)/L^*(0)$ both tend uniformly to one, and the product on the window is $(1+o(1))U_j$.

Choose arbitrary material origins and normalize each initial position and tangent by an isometry. Parametrize the curves at the record by initial scaled arclength, periodically lifting them to $\mathbb R$. The initial curvatures and their first derivatives are uniformly bounded. On any bounded interval, $k_{ss}=F-k^3/2$ bounds the second derivatives in $L^2$, and the forcing there tends strongly to zero in $L^2$. A diagonal subsequence gives initial $C^1_{\rm loc}$ convergence of curvature and a limiting equation $k_*''=-k_*^3/2$. The Frenet equations recover the initial pointed limit of position and tangent. Shift scaled time by writing $v=t-T_j/2$, so the controlled interval becomes exactly $[-T_j/2,T_j/2]$. The proposition gives convergence, on every compact subset of $\mathbb R_s\times\mathbb R_t$, to the same time-independent position, tangent and curvature. Spatial first derivatives of position converge in the initial arclength coordinate since $\partial_{s_0}X=(ds_t/ds_0)T_{\rm tan}$. The assertion uses this convergence of positions, tangents and curvatures and the smoothness of the limiting ODE solution.

The limiting immersion is a straight line or a rectangular elastica. If the scaled initial maxima stay bounded away from zero, origins at their maxima give the latter. Indeed $(k_*')^2+k_*^4/4$ is constant. Every nonzero orbit is periodic by separation between its two simple turning points, so both $\int_{\mathbb R}|k_*|$ and $\int_{\mathbb R}k_*^2$ are infinite. The new time window gives a two-sided eternal stationary limit without yielding a finite-energy nonflat limit.

There is also a peak-scale variant. If along any sequence of times $L_j M_j\to\infty$ and $D_j/M_j^5\to0$, dilation by $M_j$ normalizes the curvature maximum to one. Applying the proposition directly and pointing at a maximum produces a nonflat rectangular eternal limit. The record inequality only implies
$$
 \frac{D_j}{M_j^5}\le 2U_j^{-2}(E_j/M_j)^5.
$$
It gives the peak-scale hypothesis, for example, if $M_j/E_j$ is asymptotically larger than $U_j^{-2/5}$. The record inequality allows substantially more diffuse curvature.

## The missing step for the fourth-root bound

For any sequence of spatial dilations by $\lambda_j>0$ with uniformly bounded rescaled bending energy $E_j/\lambda_j$, the same stress inequality gives $M_j/\lambda_j\le C(E_j/\lambda_j)U_j^{-1/3}\to0$. Thus the initial pointed limits on all such scales are straight. The scale on which nonzero oscillations can survive allows the global rescaled bending energy to diverge. Vanishing space–time dissipation makes a limit stationary and still permits precisely the rectangular profiles just described.

To derive the general length estimate by contradiction from these limits would require additional control along the *same trajectory*. One sufficient new step would be to bound $U$ despite locally stationary, possibly increasingly numerous wave trains and the necks joining them. Tightness of a bounded global bending measure and nonvanishing curvature on one common scale would already contradict the estimate above. Existing global dissipation and the local gradient bounds furnish neither such tightness and nonvanishing nor an obstruction to maintaining these trains at successively larger records. They therefore do not close the fourth-root question.
