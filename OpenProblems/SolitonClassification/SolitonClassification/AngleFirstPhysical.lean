import SolitonClassification.AngleFirstGap
import SolitonClassification.AngleVariance
import SolitonClassification.LowBendingProfileRigidity

noncomputable section
open Real Set MeasureTheory
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open FullPeriod

/-- First-harmonic mass and sharp tail control for the canonical lift of
a zero-turn closed physical curve. The two coefficients ±1 are counted
together and all squared norms use the normalized arclength measure. -/
theorem zero_turn_first_harmonic (C : ClosedUnitFrenetCurve)
    (zero : (∫s in (0:ℝ)..C.period,C.positionCurvature s) = 0)
    (energy : C.period*(∫s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π) :
    let θ := centeredAngle C.period C.positionCurvature
    let V := C.period⁻¹*(∫ s in (0:ℝ)..C.period,θ s^2)
    let M := firstMass C.period_pos (fun s => (θ s : ℂ))
    (∀ s, HasDerivAt θ (C.positionCurvature s) s) ∧ Function.Periodic θ C.period ∧
    (∫ s in (0:ℝ)..C.period,θ s) = 0 ∧
    (∫ s in (0:ℝ)..C.period,Complex.exp ((θ s:ℂ)*Complex.I)) = 0 ∧
    π^2/4 ≤ V ∧ V ≤ 9/π ∧ 0 ≤ V-M ∧ V-M < 0.365^2 ∧
    1.527^2 < M ∧ M < 1.693^2 := by
  rw [C.positionCurvature_eq] at zero energy ⊢
  let θ := centeredAngle C.period C.k
  let V := C.period⁻¹*(∫ s in (0:ℝ)..C.period,θ s^2)
  let M := firstMass C.period_pos (fun s => (θ s : ℂ))
  obtain ⟨der,periodic,avg,closed,floor⟩ := lift_properties C.lowBendingCurve zero
  change π^2/4 ≤ V at floor
  change Function.Periodic θ C.period at periodic
  have per : θ C.period = θ 0 := by simpa using periodic 0
  have cz : (∫ s in (0:ℝ)..C.period,(θ s:ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal]
    change (∫ s in (0:ℝ)..C.period,θ s) = 0 at avg
    rw [avg,Complex.ofReal_zero]
  obtain ⟨part,gap⟩ := first_gap C.period_pos (f:=fun s => (θ s:ℂ)) (g:=fun s => (C.k s:ℂ))
    (by rw [per]) (fun s => (der s).ofReal_comp)
    (Complex.continuous_ofReal.comp C.continuous_k) cz
  simp only [meanSquare,Complex.norm_real,Real.norm_eq_abs,sq_abs] at part gap
  change M ≤ V at part
  change (2*π)^2*(4*V-3*M) ≤ _ at gap
  have weighted : 4*V-3*M ≤ 9/π := by
    apply (le_div_iff₀ pi_pos).mpr
    apply le_of_mul_le_mul_left _ (show 0 < 4*π by positivity)
    linarith only [gap,energy]
  have lower : 2.467 ≤ V := by
    linarith only [floor,pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2]
  have upper : 9/π ≤ 2.865 := (div_le_iff₀ pi_pos).mpr (by linarith only [pi_gt_d4])
  refine ⟨der,periodic,avg,closed,floor,?_,sub_nonneg.mpr part,?_,?_,?_⟩
  · change V ≤ 9/π
    linarith only [part,weighted]
  · change V-M < 0.365^2
    linarith only [weighted,lower,upper]
  · change 1.527^2 < M
    linarith only [weighted,lower,upper]
  · change M < 1.693^2
    linarith only [weighted,part,upper]

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.zero_turn_first_harmonic
