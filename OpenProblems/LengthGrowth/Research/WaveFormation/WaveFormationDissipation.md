# The energy required to form turning on a curvature wave

These are written proofs for a smooth, closed, normal free elastic flow. The companion Lean file checks the physical bending-energy flux on a fixed material arc and the finite-family inequality that removes the dependence on the lifetimes of the waves. The estimates for moving arcs, the analytic traces and the full formation theorem below are proved in this manuscript. The unrestricted fourth-root upper bound for length remains open. [Lean statements](../../LengthGrowth/ActualFlow/WaveFormationFlux.lean)

Write $X_t=-FN$, $F=k_{ss}+k^3/2$, $E=\frac12\int k^2\,ds$, $D=\int F^2\,ds$, $Y=\int F_{ss}^2\,ds$, $M=\|k\|_\infty$ and $S=\|k_s\|_\infty$. Here $s$ is arclength at the indicated time. On a closed flow $E'=-D$ and $D>0$. We use the differential inequality and the weighted tail estimate
$$
  D'+Y\le (36M^4+8S^2)D,\qquad \int_1^\infty D^{-2/3}Y\,dt<\infty.
$$
Both follow from the evolution of the elastic force. [Force dissipation estimates](../ForcePersistence/ForceDissipationPersistence.md)

## Signed angular flux and disjoint moving arcs

The evolution laws $(ds)_t=kF\,ds$ and $k_t=-F_{ss}-k^2F$ give $(k\,ds)_t=-F_{ss}\,ds$. For an oriented arc $I(t)$ whose endpoints are fixed material labels or move along zeros of $k$, let $\alpha(t)=\int_{I(t)}k\,ds$. The endpoint terms from moving integration limits vanish, giving
$$
 \alpha'=F_s(\text{start})-F_s(\text{end})=-\int_{I(t)} F_{ss}\,ds. \tag{1}
$$
The formula holds on smooth pieces of the endpoint paths. It integrates up to a time where both endpoints coalesce if their paths are smooth on the interior and the lobe length tends to zero. Indeed the angular mass tends to zero and the flux in (1) remains bounded on the compact smooth time slab. At a merger the new arc can inherit angular mass from several preexisting arcs.

For a slice with only simple curvature zeros, summing the signed one-lobe formulas gives
$$
  \frac d{dt}\int |k|\,ds
       =2\sum_{k=0}\operatorname{sgn}(k_s)F_s.
$$
There is no monotone direction along all smooth flows. A closed turning-one example starts with nonnegative curvature, develops negative curvature and eventually converges smoothly after length normalization to the positively oriented circle. Its total absolute curvature starts at $2\pi$, then exceeds $2\pi$ because the signed total stays $2\pi$, and eventually equals $2\pi$ by strict positivity. This proves increase and decrease over time intervals without assigning a zero-counting formula to a degenerate slice. [Actual inflection births](../FiniteSignChanges/InflectionBirths.md)

Consider finitely many space-time regions $\mathcal C_i$ swept out by arcs satisfying (1) during $[a_i,b_i]$, with pairwise disjoint interiors up to area zero for the measure $ds\,dt$. For any positive continuous weight $w(t)$ set $W_i=\iint_{\mathcal C_i}w(t)\,ds\,dt>0$. Cauchy–Schwarz on each region, followed by disjointness, gives
$$
 \sum_i\frac{|\alpha_i(b_i)-\alpha_i(a_i)|^2}{W_i}
 \le \int_{\cup_i[a_i,b_i]} w(t)^{-1}Y(t)\,dt. \tag{2}
$$
Increasing finite subsums extend (2) to countable families. Taking $w=D^{2/3}$ gives a finite tail budget which tends to zero as all times recede to infinity. For $0<\delta'<\delta$, let $m_\delta(t)$ be the maximum number of interior-disjoint material arcs each having absolute net turning at least $\delta$ at time $t$. Transport a maximizing terminal family back to $s<t$ by its material labels. At most $m_{\delta'}(s)$ of its arcs could have met the weaker threshold at $s$. Applying (2) to the others and using $\sum W_i\le\int_s^t L D^{2/3}\,dv$ gives
$$
 [m_\delta(t)-m_{\delta'}(s)]_+(\delta-\delta')
 \le \left(\int_s^t D^{-2/3}Y\,dv\right)^{1/2}
      \left(\int_s^t L D^{2/3}\,dv\right)^{1/2}. \tag{3}
$$
The count is finite since disjoint excursions consume total absolute curvature. Fixed material endpoints include angles shared across small intervening gaps. [Material turning counts](../CriticalInflectionDensity/InflectionAngularVelocity.md)

## A formation cost independent of duration

Fix $r,K>0$ and $0<\sigma\le1/4$. On $[a-r^4,b]$, with $a-r^4\ge0$, assume
$$
   M\le K/r,\qquad S\le K/r^2. \tag{4}
$$
On subintervals $[a_i,b_i]\subset[a,b]$ with $a_i<b_i$, track one-sign lobes $I_i(t)$ between curvature zeros. Take smooth endpoint paths on the open time intervals and assume the turning integrals extend continuously to the endpoints. The interiors of simultaneously active lobes must be disjoint. Write $\theta_i=\int_{I_i}|k|\,ds$ and $m_i=\max_{I_i}|k|$. For each tracked passage assume
$$
 \theta_i(a_i)=\sigma,\quad\theta_i(b_i)=2\sigma,\quad
 \sigma\le\theta_i(t)\le2\sigma,\quad m_i(t)\ge 1/r
       \quad(a_i<t<b_i). \tag{5}
$$
If there are $n$ such passages, then
$$
 E(a-r^4)-E(b)\ \ge\ \sigma\sqrt{c_\sigma/H}\;\frac n r, \tag{6}
$$
where
$$
 c_\sigma=\frac{(1-(2\sigma)^2)^2}{2(2\sigma)^3},\quad
 A=1+36K^4+8K^2,\quad \rho=\frac{\sigma}{3K},\quad
 H=4\!\left(\frac{\sqrt A}{\rho}+\rho A\right).
$$
Passages may have different durations, may overlap in time and may occur on the same material region at separate times.

**Spatial cost while a wave is active.** On a one-sign lobe set $w=|k|$, $m=\max w$ and $\theta=\int w$. Take the connected component $J$ of $\{w>m/2\}$ containing a maximum. Its endpoints have value $m/2$ and its length $\ell$ satisfies $\ell\le2\theta/m$. On the rise from an endpoint to the maximum and the fall to the other endpoint, Cauchy–Schwarz gives $\int_J w_s^2\ge m^2/\ell$. Indeed for the two lengths $l_1,l_2$ the bound is $(m^2/4)(1/l_1+1/l_2)\ge m^2/\ell$. Multiply $w_{ss}+w^3/2=\operatorname{sgn}(k)F$ by $w-m/2$ on $J$. Integration by parts and $0\le w-m/2\le m/2$ give
$$
 \int_J |F|\ge 2m/\ell-\ell m^3/2
             \ge (1-\theta^2)m^2/\theta .
$$
Since $\theta\le2\sigma\le1/2$, the last lower bound is positive. Squaring and dividing by $\ell$ gives
$$
 D_{I_i}:=\int_{I_i}F^2\,ds
 \ge\frac{(1-\theta_i^2)^2}{2\theta_i^3}\,m_i^5\ge c_\sigma r^{-5}.
$$
Summing over the active disjoint lobes and integrating in time shows that for $d_i=b_i-a_i$ and $\mathcal E=\int_{a-r^4}^bD\,dt$,
$$
 \sum_i d_i\le r^5\mathcal E/c_\sigma. \tag{7}
$$
The half-maximum estimate is also used for small turning lobes in the static analysis. [Alternating groups of curvature arcs](../CriticalInflectionDensity/AlternatingAngularGroups.md)

**Boundary flux during the same passages.** Choose a single $q\in[a-r^4,a]$ with $D(q)\le r^{-4}\int_{a-r^4}^aD$. Integrating the differential inequality from $q$ to $b$ gives $\int_a^bY\le A r^{-4}\mathcal E$. Integration by parts on the full closed curve and then Cauchy–Schwarz in time give $\int_a^b\!\int F_s^2\,ds\,dt\le \sqrt A\,r^{-2}\mathcal E$. This uses the preceding time interval once for the whole family.

Each active lobe has arclength at least $\sigma r/K$ by (4) and (5). At each of its endpoints take the inward interval of length $h=\rho r$. The two intervals on each lobe are disjoint and all intervals on distinct active lobes have disjoint interiors, including those on lobes sharing an endpoint. For differentiable $v$ on such an interval $J$,
$$
 |v(\text{endpoint})|^2\le (2/h)\int_J v^2\,ds+2h\int_J v_s^2\,ds.
$$
This follows by writing the endpoint value as $v(x)$ plus the integral of $v_s$, squaring, using Cauchy–Schwarz and averaging in $x$. Apply the estimate to $v=F_s$ at both ends and use $|A_1-A_2|^2\le2|A_1|^2+2|A_2|^2$ in (1). At each time,
$$
 \sum_{\rm active}|\theta_i'|^2
       \le (4/h)\int F_s^2\,ds+4hY .
$$
The bounded endpoint forces make each $\theta_i$ Lipschitz across the ends of its time interval. Integrating and applying temporal Cauchy–Schwarz separately on each passage gives
$$
 \sum_i \sigma^2/d_i\le H r^{-3}\mathcal E. \tag{8}
$$
Finally $(n\sigma)^2\le(\sum d_i)(\sum \sigma^2/d_i)$. Equations (7) and (8) yield (6). At different scales this argument sums directly only when the extended time intervals have bounded overlap. With multiplicity $p$ the sum of their energy drops is at most $p$ times the energy lost on their union.

## Energy transport after the turning has formed

For $E_I=\frac12\int_I k^2\,ds$ and $D_I=\int_I F^2\,ds$ on a material interval or a lobe with moving zero endpoints, the physical energy balance is
$$
    E_I'=-D_I+[k_sF-kF_s]_{\rm start}^{\rm end}. \tag{9}
$$
Indeed the differentiated density is $(-kF_{ss}-k^3F/2)\,ds$ in material coordinates. Integrating twice by parts yields (9). At a moving zero both the extra endpoint term and $kF_s$ vanish. Let $\mathbf S=(k^2/2)T+k_sN$. Then $\mathbf S_s=FN$. On a zero path with position $Z(t)$, its velocity differs from $-FN$ by a tangent vector, so $k_sF=-\mathbf S\cdot Z'(t)$ at that endpoint. Fluxes cancel exactly across shared endpoints of adjacent lobes.

There is an integrated bound for the energy received by already formed waves. Keep (4), the same time slabs and the interior disjointness of active lobes, and require only $\theta_i(t)\ge\sigma$ along them. Set $B_i=E_{I_i}(b_i)-E_{I_i}(a_i)+\int_{a_i}^{b_i}D_{I_i}\,dt$ and $H_E=4K^2(\rho^{-1}+\rho\sqrt A)$. Then
$$
       \sum_i |B_i|^2/d_i\le H_E r^{-5}\mathcal E. \tag{10}
$$
Use the same two inward arcs of length $\rho r$ at each lobe, now applying the trace estimate to $F$. By (9) and $|k_s|\le K/r^2$, the sum of the squares of the instantaneous endpoint flux differences is at most
$$
 \frac{4K^2}{r^4}\left(\frac{D}{\rho r}+\rho r\int F_s^2\,ds\right).
$$
Integration on $[a,b]$, the earlier bound $\iint F_s^2\le\sqrt A\,r^{-2}\mathcal E$, and temporal Cauchy–Schwarz on each lobe prove (10). In particular, if each lobe gains at least $\eta/r$ of bending energy in time $d_i\le T r^4$, then $\mathcal E\ge n\eta^2/(H_E T r)$. Slow transfer on already formed waves can evade this estimate as $T$ increases. During the small-turning crossings in (5), the spatial force bound supplies the separate duration estimate (7) that removes this loss.

There is no pointwise upper bound for a lobe's incoming energy flux in terms of a fixed multiple of its own $D_I$, even with uniform bounds on $M$ and $S$. Take one positive half-period $u$ of a nonzero solution of $u''+u^3/2=0$, on $[0,\ell]$, with $u'(0)=p>0$. Extend by this same solution to a neighbourhood of the interval. Choose $\phi\in C_c^\infty((-1,1))$ with $\phi(0)=\phi'(0)=0$ and $\phi''(0)=-1$. Add $\varepsilon^2\phi(s/\varepsilon)$ near the left endpoint. The two zeros and their nonzero slopes are unchanged, and the arc stays strictly positive in its interior for small $\varepsilon$ by $C^1$ convergence and the original simple endpoints. Now $F(0)=-1$, $F(\ell)=0$, and the incoming flux is exactly $p$. The force is uniformly bounded on its perturbed support of length at most $2\varepsilon$ and vanishes on the rest of the lobe. Thus $D_I=O(\varepsilon)$ and $E_I'(0)=p-O(\varepsilon)>0$.

The same example admits exact position closure with arbitrarily small *whole-curve* dissipation. Normalize the rectangular oscillator to $Q(0)=0$, $Q'(0)=1/2$. The conserved quantity $Q'^2+Q^4/4=1/4$ gives peak one and a positive half-period of length $h$. Its signed turning is $4\int_0^1 y/\sqrt{1-y^4}\,dy=\pi$, and the next half-period has turning $-\pi$. Choose $A\in C_c^\infty((0,1))$, $0\le A\le1$, equal to one on $[1/3,2/3]$. For large integers $j$ put
$$
 R\int_0^1 A=(2j+1)h,\qquad a(s)=A(s/R),\qquad
 \Phi(s)=\int_0^s a(v)\,dv,\qquad k_0(s)=a(s)Q(\Phi(s)),\quad s\in[0,R].
$$
Then $\int_0^R k_0=\int_0^{(2j+1)h}Q=\pi$ by the chain rule, including the flat parts of $a$. Direct differentiation gives
$$
 k_0''+k_0^3/2=a''Q(\Phi)+3aa'Q'(\Phi),
$$
so the integral of its square is at most $C/R$ for $R\ge1$. Both $k_0$ and $k_0'$ are bounded independently of $R$. For large $R$ the long plateau $a=1$ contains a full positive half-period with room on either side. At its left endpoint insert the above $\varepsilon^2$-perturbation. We may choose $\int\phi=0$ by an additional bump in $(-1,-1/2)$, which preserves its prescribed jet at zero. The modified curvature then still integrates to $\pi$. Extend periodically with period $R$ and integrate $\vartheta'=k$, $X'=(\cos\vartheta,\sin\vartheta)$. Since the tangent reverses after $R$, $X$ is a regular closed curve of length $2R$.

On the resulting actual closed initial curves $M,S$ are bounded independently of $\varepsilon,R$, and $D(0)\le C(\varepsilon+R^{-1})$. The selected positive lobe satisfies $E_I'(0)=1/2-O(\varepsilon)$, with the same error bound independent of $R$. Its simple endpoints continue for a short time on the smooth normal free elastic flow. Given any $B>0$, choose $\varepsilon$ small and $R$ large so $E_I'(0)> B D(0)$. Continuity gives some interval $0<s<t$ on which $E_I(t)-E_I(s)>B\int_s^t D(v)\,dv$. Changing the sign of $\phi$ reverses the instantaneous incoming flux.

Even a uniform initial bound on each fixed curvature derivative allows this ratio to be unbounded. Use a bump $\varepsilon\phi(s-s_0)$ of fixed support about the left endpoint $s_0$, smaller than the half-period, with the same zero mean and prescribed jet. The flux is now $\varepsilon/2$, the lobe dissipation is $O(\varepsilon^2)$ and the whole-curve dissipation is $O(\varepsilon^2+1/R)$. Taking $R\ge\varepsilon^{-2}$ again yields the assertion by continuity. The comparison interval may shrink with $B$ and the energy gain may vanish. Neither example controls the work during a fixed relative increase in lobe energy.

The turning cost (6) depends on the least peak during a passage through $[\sigma,2\sigma]$. A lobe may already carry that amount of turning when broad and shallow, then receive energy through (9). On actual flows the merging of small opposite-sign gaps can also reveal turning already present on longer material arcs. Current estimates do not relate the sum of peak curvatures at later records to passages satisfying (5) on time slabs of bounded multiplicity. This prevents summing (6) to settle the general length problem. [Appearance of alternating arcs on actual flows](../CriticalInflectionDensity/AlternatingAngularBirths.md) · [Long windows at large records](SpacetimeRecordLimits.md)
