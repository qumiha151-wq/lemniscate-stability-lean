# The physical angle, phase and symmetry tests

These theorems concern the actual arclength curve. The first group needs no similarity equation. The second group needs no upper bound on bending.

## Selecting the first harmonic

Let $L$ be the period and $k$ the signed curvature of the curve. The Lean theorem `ClosedSimilarity.ClosedUnitFrenetCurve.normalized_angle` in [AnglePhasePhysical.lean](../../SolitonClassification/AnglePhasePhysical.lean) assumes only
$$
 \int_0^L k=0,\qquad L\int_0^L k^2\le36\pi .
$$
It constructs a real phase $t$, a positive number $a$ and an angle $\varphi$ with $\varphi'(s)=k(s+t)$. The angle is periodic with mean zero, $\int_0^L e^{i\varphi}=0$, and its complex coefficient at frequency $+1$ equals the positive real number $a$. With normalized arclength integration put $V=L^{-1}\int_0^L\varphi^2$ and $M=2a^2$. Lean proves
$$
 \frac{\pi^2}{4}\le V\le \frac9\pi,\qquad
 1.527^2<M<1.693^2,\qquad 0\le V-M<0.365^2.
$$
The full squared norm of the first harmonic is $M$. The residual $V-M$ is the squared norm of all higher frequencies because the mean vanishes.

[AngleVariance.lean](../../SolitonClassification/AngleVariance.lean) integrates curvature and subtracts the mean. Closure and the pointwise inequality $\pi^2/4\le x^2+\pi\cos x$ give the lower bound on $V$. [AngleFirstGap.lean](../../SolitonClassification/AngleFirstGap.lean) uses Parseval and integration by parts on every Fourier coefficient. Separating the two frequencies $\pm1$ gives
$$
 (2\pi)^2(4V-3M)\le L\int_0^L k^2.
$$
[AngleFirstPhysical.lean](../../SolitonClassification/AngleFirstPhysical.lean) applies these estimates to the original physical curvature. [AngleFirstPhase.lean](../../SolitonClassification/AngleFirstPhase.lean) proves conjugacy and translates the arclength origin using the argument of the first coefficient. This verifies the phase selection step of [PeriodicAngleModes.md](PeriodicAngleModes.md).

## Two independent symmetry tests

Suppose $F=k''+k^3/2=-aP-bQ$ where $P=(X-O)\cdot N$ and $Q=(X-O)\cdot T$ are computed relative to the similarity center $O$. Here $a$ denotes dilation. [AngleProfileRoute.lean](../../SolitonClassification/AngleProfileRoute.lean) translates both tests back to the original physical coordinates.

1. If $\varphi(s+L/2)=-\varphi(s)$, then $b=0$ and $X(s+L/2)$ is the reflection of $X(s)$ in a fixed line through $O$.
2. The identity $\varphi(-s)=\varphi(s)$ for all $s$ is equivalent to $X(t)=O$ and $k(t)=0$. This equivalence allows arbitrary rotation.

The first implication holds for any positive shift reversing curvature. Such a shift also reverses $F$ and its derivative. Curvature has a zero by continuity. At each zero the support equations $P'=-kQ$, $Q'=1+kP$ give $F'=-b$. At the shifted zero this same value must have the opposite sign, giving $b=0$.

[AngleSymmetrySupport.lean](../../SolitonClassification/AngleSymmetrySupport.lean) treats a shift or a reversal $J$ with derivative $\varepsilon=\pm1$ and $k(Js)=-k(s)$. Define $A=P+P\circ J$ and $B=Q-\varepsilon Q\circ J$. For the shift use the conclusion $b=0$. In either case
$$
 A'=-kB,\qquad B'=kA,\qquad aA+bB=0.
$$
The squared radius is constant. At a point where $k\ne0$, differentiation gives the independent relation $bA-aB=0$. Thus $A=B=0$ everywhere. For a reversal the fixed point is the centered inflection. The converse follows from uniqueness for the support system at that point.

[AngleSymmetryPhysical.lean](../../SolitonClassification/AngleSymmetryPhysical.lean) obtains the fixed reflection matrix in position coordinates and the centered inflection equivalence. [AngleSymmetryReduction.lean](../../SolitonClassification/AngleSymmetryReduction.lean) also applies the earlier [turn bounds](TurnBand.md) when both symmetries and the energy cap hold.

## Scope

The proofs of the two symmetry hypotheses from the energy cap are still needed for a complete Lean classification. The [half-shift argument](HalfShiftSymmetry.md) and [odd-frequency reflection argument](OddFrequencyReflection.md) describe the analytic steps. The [verification record](AngleProfileVerification.json) includes the nine new modules, the cumulative project import and the axiom audit.
