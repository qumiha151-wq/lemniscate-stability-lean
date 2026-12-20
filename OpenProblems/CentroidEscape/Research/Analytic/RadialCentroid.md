# Escape of the arclength centroid by a transverse first moment

**An analytic argument for the centre-of-mass question in [Miura and Wheeler, Section 1.2](https://arxiv.org/html/2404.12619v3#S1.SS2).** We use the radial expander construction and the transverse displacement of its limiting orbit. The argument requires no numerical integration. It also gives a nonzero leading coefficient for the centroid on infinitely many primitive profiles. The previous [complete Lean proof](../../FullVerification.txt) of existence, using a different concrete solution, remains available.

## 1. Statement and normalization

For a smooth closed unit-speed immersion $X$ of length $L$, write $T=X_s$, $N=JT$ with $J$ the positive quarter-turn, $T_s=kN$ and
$$
        S=(k^2/2)T+k_sN,\qquad A^2=\max|S|,\qquad
        \overline X=L^{-1}\int_0^L X\,ds .
$$
Consider the pure expanders $k_{ss}+k^3/2=-X\cdot N$, centered at zero. Let $\gamma$ be the mean of $U^2/2$ for the periodic oscillator $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$. Put
$$
 D=\sqrt{3\gamma},\qquad \omega=\sqrt{\gamma/3},\qquad
 \Lambda_*=2D(1+1/\gamma),\qquad
 c_*=D^{1/3} C_{\rm f},
$$
where $C_{\rm f}\le-1/100$ is the [signed displacement of the positive incoming orbit](../../../SolitonClassification/Research/HighStress/FrozenSign.md).

**Theorem.** Along the primitive turning-one sequence of [radial expanders](../../../SolitonClassification/Research/HighStress/RadialWave.md), choose a point of maximum stress and put $e=S/|S|$ there. Then
$$
       \frac{|\overline X\cdot Je|}{A^{1/3}}
             \longrightarrow
       \frac{\pi D |c_*|}{2\omega\Lambda_*}>0.                        \tag{1}
$$
In particular infinitely many geometrically distinct smooth closed free elastic flows of turning number one have escaping arclength centroid. Each can be rotated so the first coordinate of the centroid tends to positive infinity. The conclusion concerns a mean position and entails no claim about migration of the whole image.

The proof needs the existence of the radial sequence, the displacement at the midpoint of a limiting diameter and comparison with the mean oscillator on one arc. It does not require uniqueness of the nearly shortest profiles.

## 2. Two estimates on the oscillating arc

Take $e$ to be the positive real direction and set $\delta=A^{-2/3}$. At the chosen stress maximum write $X/(DA)=u+iv$. For these profiles
$$
          L/A\to\Lambda_*,\quad |u|=O(\delta),\quad
          |v|/\delta\to |c_*|.                                         \tag{2}
$$
Here the first limit and the single limiting traversal of the diameter are in the radial construction. The bound on $u$ is from Section 1 of the [period comparison](../../../SolitonClassification/Research/HighStress/ClosedPeriodRemainders.md). For the last limit one needs only the single-end formula (6) in [the transverse matching argument](../../../SolitonClassification/Research/HighStress/LogarithmicLength.md). At the stress maximum the scaled transverse quantity there is $v/D$, the matching scale is $(DA)^{-2/3}$ and the rotation parameter vanishes. Their quotient tends along a subsequence to one of $\pm C_{\rm f}$. Every subsequence admits such a further subsequence, giving the stated absolute limit. The auxiliary sign is independent of the optional enclosure of $C_{\rm f}$.

For a fixed sufficiently large $K$ put $q=\pi/2-K\delta$. On the arc centered at the maximum use the slow comparison variable $x$, where $ds=A r\,dx/\omega$ and $r=\sqrt{|S|}/A$. Section 2 of the period comparison, specialized to zero rotation, gives uniformly for $|x|\le q$
$$
 \begin{aligned}
   X/(DA)&=(u+iv)\cos x+\sin x+O(\delta^2),\\
   r(x)&=\cos x+O(\delta),\qquad 0\le r\le 1 .                         \tag{3}
 \end{aligned}
$$
Indeed the stress vector in those coordinates differs from $\cos x-(u+iv)\sin x$ by $O(\delta^3/\cos^2 x)=O(\delta)$ before taking the norm. The position uses the integrated estimate, one order more accurate. The interval is contained in a single period by the length comparison in Section 3 of the transverse matching argument.

## 3. The remaining arc

The complementary arc has uniformly bounded transverse coordinate. Here a bound depending on the fixed cut constant $K$ is harmless. We give details because an estimate of order $o(A)$ alone would not suffice.

In the radial construction both outward arcs have physical length $R\sim DA$. On each, the tangent angle differs from its value at stretched time $D_R/2$ by at most
$$
       C(e^{-\mu t}+e^{-\mu(D_R-t)}),\qquad
       t=\tfrac34((1+s)^{4/3}-1),\quad D_R=t(R).
$$
This follows by integrating (6) of the construction. Since $ds/dt\le1$ and $X(0)$ at the central mark is bounded, the position is $sE_0+O(1)$ uniformly from $s=0$ to $s=R$ in each outward orientation, with $E_0$ the corresponding middle tangent.

The endpoints of (3) are within $O(A^{-1/3})$ in arclength of the outward cuts $s=R$. To see this, $r\le C\delta$ on the radial arcs by the weighted curvature bounds, whereas $r\ge \cos x/2$ on the entire comparison arc. Choose $K$ large. Thus the comparison arc lies inside the oscillating traversal. Its two half-lengths divided by $A$ tend to $1/\omega$ by (3), so the endpoints approach the two cuts on the slow scale. At either endpoint $r=O_K(\delta)$. On the wave near that cut use the lower bound $|S|/R^2\ge c_1(\tau-\tau_1)$ for $\tau\ge\tau_1$ in the [radial construction](../../../SolitonClassification/Research/HighStress/RadialWave.md), where $\tau$ is distance from the cut divided by $R$, and $\tau_1=O(R^{-4/3})$. This gives distance $O(A\delta^2)=O(A^{-1/3})$ as claimed, including points before $\tau_1$.

At each comparison endpoint the transverse coordinate is $O(A\delta^2)$ by (2)–(3) and $\cos q=O(\delta)$. Unit speed transfers this bound to the adjacent cut. Thus $R|E_0\cdot Je|=O(1)$, and the uniform formula $X(s)=sE_0+O(1)$ proves the required bound on both radial portions. The two extra end pieces satisfy the same bound. In particular
$$
            \left|\int_{\rm complement} X\cdot Je\,ds\right|=O(A).    \tag{4}
$$

## 4. The first moment and the flow

Choose the sign of the transverse axis $n=\pm Je$ so that the height at the maximum is positive. Let $d=A^{1/3}=A\delta$. On the comparison arc set $y=(X\cdot n)/(Dd)$. Extend both $y$ and $r$ by zero to $[-\pi/2,\pi/2]$. By (2)–(3) the limits are uniform,
$$
              y\to |c_*|\cos x,\qquad r\to\cos x.
$$
The omitted end intervals cause no difficulty since $\cos x=O(\delta)$ there. Now
$$
 \frac{\overline X\cdot n}{d}
    =\frac{1}{L/A}\left(
       \frac D\omega\int_{-\pi/2}^{\pi/2} y(x)r(x)\,dx+O(1/d)\right)
    \longrightarrow \frac{D |c_*|}{\omega\Lambda_*}\frac\pi2 .
$$
This proves (1). In particular, after a rotation of each sufficiently late profile the first coordinate of $\overline X$ is strictly positive. Here $A$ indexes different initial shapes. For time evolution now fix any one of them. Its free elastic flow is
$$
                   X(t,s)=\rho(t)X(s),\qquad \rho(t)=(1+4t)^{1/4}.
$$
Indeed $\rho'=\rho^{-3}$ and the elastic force scales by $\rho^{-3}$, giving the required normal velocity. A tangential reparametrization can remove the tangential velocity and leaves the arclength average unchanged. The first moment scales by $\rho^2$ and the length by $\rho$, so the centroid is exactly $\rho(t)\overline X$. This proves escape.

## 5. Scope of verification

The independent centroid project contains a [cosine moment lemma](../../CentroidEscape/AnalyticMoment.lean), the [scaling identity](../../CentroidEscape/AnalyticDilation.lean) and the [asymptotic and escape deductions](../../CentroidEscape/AnalyticEscape.lean). The last module takes the moment decomposition, its uniform comparison estimates and the bound on the return as explicit inputs, using $D/\omega$ as weight and $|c_*|$ as drift. The [audit](AnalyticVerification.json) checks these modules separately. The [incoming sign theorem](../../../SolitonClassification/SolitonClassification/IncomingSign.lean) belongs to the classification project. A [separate Lean project](../Radial/README.zh.md) now imports both base projects and proves (1) and the infinite family of smooth escaping flows without additional estimates as hypotheses. It integrates the uniform limits on the outward and returning segments and evaluates a semicircle area. This route bypasses the intermediate oscillatory estimates above. The [original complete verification](../../FullVerification.txt) independently proves existence without those inputs.
