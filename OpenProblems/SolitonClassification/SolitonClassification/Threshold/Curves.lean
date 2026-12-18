import SolitonClassification.Threshold.Orbits
import SolitonClassification.EntireCurvatureRigidity

/-! # A circle alternative on the actual immersed curve -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Threshold

/-- An actual immersed closed arclength curve. The velocity law allows all
translations and arbitrary angular coefficient. The first alternative gives
the exact parametrized circle, allowing multiple covers. -/
theorem closed_curve (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀ s,c.positionForce s = -a*c.normalSupport s - b*c.tangentSupport s +
      vx*c.ty s - vy*c.tx s) :
    let R := Real.sqrt ((∫ s in 0..c.period, c.k s^2)/c.period)
    let M := (∫ s in 0..c.period, c.k s)/c.period
    0 < a ∧ 0 < R ∧
    ((∃ (K : ℝ) (O Z : ℂ), K ≠ 0 ∧ K^4 = 2*a ∧ Z ≠ 0 ∧ (∀ s,c.k s = K) ∧
      ∀ s : ℝ, (c.x s : ℂ) + (c.y s : ℂ)*Complex.I =
        O + Z * Complex.exp (((K*s : ℝ) : ℂ)*Complex.I)) ∨
    ((∃ p ∈ Icc 0 c.period, c.k p < -7*R/8) ∧
      (∃ q ∈ Icc 0 c.period, 7*R/8 < c.k q) ∧
      (∃ p ∈ Icc 0 c.period, c.k p < -7*(R+gap*(R-M))/8) ∧
      (∃ q ∈ Icc 0 c.period, 7*(R+gap*(R+M))/8 < c.k q) ∧
      (∃ p ∈ Icc 0 c.period, ∃ q ∈ Icc 0 c.period, 7/4*(1+gap)*R < c.k q-c.k p))) := by
  obtain ⟨z,he⟩ := c.exists_centered_profile_with_curvature a b vx vy law
  dsimp only
  rw [←he]
  have hL := c.period_pos
  refine ⟨z.dilation_pos hL,(rms z hL).1,?_⟩
  rcases dichotomy z hL with hh|⟨lo,hi,span⟩
  · left
    obtain ⟨K,hk,hd,hc,_⟩ := hh
    have hkc : ∀ s, c.k s = K := by rw [←he]; exact hc
    obtain ⟨O,Z,hz,pos⟩ := c.low_bending_circle_parametrization K hk hkc
    exact ⟨K,O,Z,hk,hd,hz,hc,pos⟩
  · right
    have hn : ¬ ∃ q, ∀ u, z.k u = q := by
      rintro ⟨w,hw⟩
      obtain ⟨p,_,hp⟩ := lo
      obtain ⟨q,_,hq⟩ := hi
      rw [hw] at hp hq
      linarith [(rms z hL).1]
    obtain ⟨lm,hm⟩ := excursions z hL hn
    exact ⟨lo,hi,lm,hm,span⟩

end ClosedSimilarity.Threshold

#print axioms ClosedSimilarity.Threshold.closed_curve
