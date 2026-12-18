# The Bernoulli lemniscate uniquely minimizes normalized bending among noncircular closed similarity profiles

**Theorem.** Let $X$ be a smooth closed immersed planar similarity profile of the free elastic flow. Write $L$ for its arclength period, $k$ for the signed curvature and
$$
                          U=L\int_0^L k^2\,ds .
$$
If $U\le36\pi$, then $X$ is a once-covered circle or a once-covered Bernoulli lemniscate, up to reparametrization and similarity. Equivalently, every noncircular profile has $U\ge36\pi$, with equality precisely for the once-covered Bernoulli lemniscate.

The theorem allows an arbitrary infinitesimal similarity at the outset. There is no assumption of symmetry, choice of center on the image, or sign condition on curvature or elastic force. Here noncircular means that the image is not a circle. The result is about similarity profiles. For general immersions of turning number zero the Euler figure-eight elastica has strictly lower bending than the Bernoulli lemniscate.

[Single-file English manuscript](LeastNoncircle.tex) · [Lean checks for the half-shift estimates](HalfShiftScalar.md)

> The [centered pure dilation step](../Endpoint/README.md) now has a Lean proof, including the multiplicity-one conclusion. The argument below explains the additional reductions for general profiles.

> For zero signed turn and two weak curvature sign intervals the [paired-arc proof](../Paired/README.md) now gives the full conclusion in Lean, allowing rotation and arbitrary translation. It avoids the half-shift argument in that case.

> The [turning and dissipation theorem](../Turning/README.md) now proves the entire zero-turn case in Lean. Its proof controls the direction of every curvature crossing and bypasses the two symmetry reductions in Section 3.

> The [minimum theorem](../Minimum/README.md) now gives a full Lean proof of the sharp minimum, its equality characterization and both witnesses. It applies without a winding hypothesis and allows rotation.

**Verification status.** This is a written analytic proof, with the detailed estimates linked in their order of use. It does not invoke a computer-assisted shooting theorem. Parts have been checked in Lean. The full classification is not yet a Lean theorem. This does not classify the higher-energy profiles.

## 1. The only remaining turning number is zero

Use the convention $N=J\tau$ for the left normal, with unit tangent $\tau$, and let $F=k_{ss}+k^3/2$. The normal velocity is $-F$. If the generator is $Z=v+aX+bJX$, then $F=-Z\cdot N$. For $W=k^2\tau/2+k_sN$ the identity $W_s=FN$ gives
$$
             \int F^2\,ds=\int W\cdot Z_s\,ds=\frac a2\int k^2\,ds.
$$
Thus $a>0$. Indeed $F=0$ would make $W$ constant, contradicting $\int W\cdot\tau\,ds=\int k^2\,ds/2>0$ and closure. Translate to the unique center and scale by $a^{1/4}$ so the new dilation coefficient is one.

If $n$ is the turning number, Cauchy–Schwarz gives $4\pi^2 n^2\le U$, excluding $|n|\ge2$. When $|n|=1$, the [one-turn estimate](../LowBending/OneTurnThreshold.md) forces constant curvature because $36\pi<4\pi^2+74$. Only its force-ball, closure and interpolation argument is needed here. The scale-invariant bending along a similarity is constant, so that argument applies with equality in the force-ball condition. This proves the circle case.

## 2. Closure fixes the phase and controls deviations

Suppose $n=0$. Use $t=2s/L$ with integration normalized by $\langle f\rangle=\tfrac12\int_0^2 f$. Rotate the mean-zero periodic tangent angle $\theta$ into the chosen frame and translate the parameter to put the first harmonic along the positive cosine. In these coordinates $\langle e^{i\theta}\rangle=0$ and $\langle\theta'^2\rangle=U/4\le9\pi$.

The reference $\psi$ here is the Euler elastica angle. Its virtue is that it is stationary under the closure constraint, so the linear term in the energy difference is controlled by a quadratic remainder. The [reference identities](ReturningAngleModes.md), with the short [elliptic constant calculation](EulerConstants.md), and the [periodic angle estimate](PeriodicAngleModes.md) give
$$
 \|\theta-\psi\|_2^2<0.005,\qquad
 \|\theta'-\psi'\|_2<0.51,\qquad
 \|\theta-\psi\|_\infty<0.222.
$$
This step applies to the entire period, before any geometric symmetry or monotonicity is known.

## 3. Two comparisons force a centered inflection

First decompose $\theta=q+m$ by the shift $t\mapsto t+1$, so $q(t+1)=-q(t)$ and $m(t+1)=m(t)$. The lowest nonconstant frequency of $m$ has two real components. Closure controls one. For the other we use the mean of the similarity equation, in which the pitch term integrates to zero. It relates a cubic curvature moment to signed area. The area computation is given in [the signed-area lemma](PeriodicAreaMode.md), and its application to the half shift, including the two real components together, is in [the high-frequency energy estimate](HalfShiftEnergy.md).

Set $p=m'$. If $p\ne0$, delete its frequency $2\pi$ to form $w$ and put $u=w/\|w\|_2$. The two moment bounds force $\|p-w\|_2\le0.79\|w\|_2$, so $\|w\|_2>0$. In the period-two scale write $\mathcal F=\theta'''+\theta'^3/2$. Testing its differential expression against $u$ gives
$$
 -\langle\mathcal F,u\rangle>65\|w\|_2.
$$
On the other hand, testing its geometric expression and eliminating translations and rotation by projection gives
$$
 |\langle\mathcal F,u\rangle|<63\|w\|_2 .
$$
The [support comparison](HalfShiftSymmetry.md) proves the latter estimate without placing the center at the centroid. Hence $p=0$, so $m=0$ and $\theta(t+1)=-\theta(t)$. The angular coefficient vanishes.

For the second comparison decompose $\theta$ under reflection $t\mapsto-t$ and now let $p$ be the derivative of its odd part. The first comparison removes every even frequency. Phase alignment removes the first sine frequency. Thus $p$ consists entirely of cosine frequencies $3\pi,5\pi,\ldots$. The [second reflection proof](OddFrequencyReflection.md) shows, for $p\ne0$ and $u=p/\|p\|_2$, that
$$
 -\langle\mathcal F,u\rangle>25.6\|p\|_2,\qquad
 -\langle\mathcal F,u\rangle<22\|p\|_2 .
$$
Consequently $\theta(-t)=\theta(t)$. In the frame based at the similarity center, the remaining translation in the periodic primitive of the tangent must vanish. In particular $X(0)=0$ and $k(0)=0$.

## 4. The centered profile is determined

The [centered dilation comparison](AnalyticCentered.md) now applies. It first rules out all additional curvature zeros on the open half period. Closure bounds its absolute turn $T$ between $4.32$ and $4.85$. Using the turning angle as the independent variable, the two support equations have the same linear part. Subtracting an explicit comparison pair and integrating the derivative of a determinant bounds the relative curvature error. The [half-arc contraction](HalfArcContraction.md) then gives $T=3\pi/2$ and the Bernoulli leaf. Central inversion supplies the second leaf. This step uses no prior enumeration of the self-intersections.

## 5. Attainment

For the Bernoulli lemniscate take the normalization $r^2=\cos(2\phi)$. Each of its four congruent radial branches has $ds=|dr|/\sqrt{1-r^4}$ and $|k|=3r$. The reconstruction in [the half-arc proof](HalfArcContraction.md) also gives the normalized similarity solution. The beta integrals yield
$$
 U=144\left(\int_0^1\frac{dr}{\sqrt{1-r^4}}\right)
       \left(\int_0^1\frac{r^2\,dr}{\sqrt{1-r^4}}\right)
   =9\,\mathrm B(1/4,1/2)\mathrm B(3/4,1/2)=36\pi .
$$
An $m$-fold traversal multiplies $U$ by $m^2$. This proves both attainment and the claimed uniqueness.

## What the Lean checks cover

* The one-turn estimate has [verified scalar inequalities](../../SolitonClassification/OneTurnThreshold.lean). Its application at the full threshold above uses written analytic estimates.
* [The first-turn obstruction](CenteredHalfSign.md) and [the physical turn interval](TurnBand.md) have Lean proofs. [Exact-turn identification](ExactTurn.md) is separately formalized.
* [Return-arc identities](RotationReturn.md) and [a reduction to two spectral bounds](RotationOdd.md) support an alternative proof for centered profiles with rotation allowed initially. They are not assumptions of the full-period argument.
* [The scalar half-period argument](HalfShiftScalar.md) verifies the contradiction between the bounds on the two projected tests, assuming the specified Fourier and geometric estimates.
* The Fourier estimates for general zero-turn curves, their application to the two symmetries, and the angular comparison and contraction are not yet completely connected in Lean. The older interval shooting calculations are unnecessary for this proof.
