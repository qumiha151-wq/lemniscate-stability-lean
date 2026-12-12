# An equivalent spatial condition for the fourth-root length bound

For a smooth forward normal free elastic flow of immersed closed plane curves, let $s$ be arclength, $e=k^2/2$, $E=\int e\,ds$, and $L$ the length. On each time slice define $a(x)>0$ by

$$
 V_{a(x)}(x)=1,\qquad
 V_r(x)=r\int_{\mathbb R}(1+|x-y|/r)^{-20}e(y)\,dy
$$

on the periodic arclength lift. Write $U_1(t)=\int e(x)a(x)\,dx$ over one period. Then

$$
 L(t)=O((1+t)^{1/4})\qquad\Longleftrightarrow\qquad
                 \sup_{t\ge0}U_1(t)<\infty.
$$

The [full equivalence](../../LengthGrowth/ActualFlow/RadiusPacking.lean) is verified by Lean for the actual flow. Boundedness of $U_1$ on every such flow remains open. The criterion only asks for an instantaneous spatial bound. A finite full-time integral of the corresponding weighted dissipation would already fail on circles.

## Why the bound is sufficient

The [radius](../../LengthGrowth/ActualFlow/AveragingRadius.lean) is positive, unique, continuous and periodic. Write $H=\max e$ and $D=\int F^2\,ds$ where $F=k_{ss}+k^3/2$. The defining integral gives $a\ge c H^{-1/2}$. The [density estimate](../../LengthGrowth/ActualFlow/AveragedEnergyDecay.lean) gives $H^3\le CED$. Therefore $E\le C U_1 (ED)^{1/6}$. A uniform bound on $U_1$ gives $-E'=D\ge c_X E^5$, so $E=O((1+t)^{-1/4})$. The [length implication](../../LengthGrowth/ActualFlow/RadiusQuarterLength.lean) uses the energy-to-length theorem for normal flows. Analytically one may sum the secant inequality $|L(t)-L(s)|^2\le(t-s)(E(s)^2-E(t)^2)$ on dyadic time intervals.

## Why it is necessary

The static estimate is $U_1^2\le C EL$. The main observation is that the second moment $\int e\,a^2$ is controlled by length alone. Let $R=\max a$. Use one-sided triangles $(a(y)-h)_+$ for $0\le h\le R$. Integration in $h$ gives $a(y)^2/2$. At fixed $h$ translate $x=y+h$ using periodicity. The total integral now has inner integral

$$
 \int_0^R (a(x-h)-h)_+\,e(x-h)\,dh.
$$

On its support, $h\le a(x-h)$. The kernel comparison gives $V_{a(x-h)}(x)\le 2^{20}$. Since $V_r(x)/r$ is nondecreasing in $r$, it follows that $a(x-h)\le2^{20}a(x)$. Hence the inner integral is bounded by $2^{20}(1+2^{20})^{20}V_{a(x)}(x)$, an absolute constant. [Overlap estimate](../../LengthGrowth/ActualFlow/RadiusOverlap.lean)

Integration in $x$ followed by Cauchy–Schwarz proves the static estimate. Finally $D\ge E^2/L^3$ and $E'=-D$ imply $E=O((1+t)^{-1/4})$ under the fourth-root length bound, giving bounded $EL$. The [verification record](CriticalRadiusVerification.json) includes hashes of all three new modules and the cumulative axiom audit.
