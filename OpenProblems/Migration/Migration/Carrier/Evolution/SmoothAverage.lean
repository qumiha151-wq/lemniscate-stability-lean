import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Parameter derivatives commute with a compact average for smooth integrands -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : P × ℝ → E}

def unitAvg (F : P × ℝ → E) (x : P) := ∫ t in Icc (0:ℝ) 1, F (x,t)

def paramD (F : P × ℝ → E) (p : P × ℝ) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ P ℝ)

omit [ProperSpace P] [CompleteSpace E] in
theorem paramD_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (paramD F) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_comp contDiff_const

omit [ProperSpace P] [CompleteSpace E] in
theorem hasParamD (h : ContDiff ℝ ∞ F) (x : P) (t : ℝ) :
    HasFDerivAt (fun z => F (z,t)) (paramD F (x,t)) x := by
  have a := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  exact ((contDiff_infty_iff_fderiv.mp h).1 (x,t)).hasFDerivAt.comp x a

omit [CompleteSpace E] in
theorem unitAvg_deriv (h : ContDiff ℝ ∞ F) (x : P) :
    HasFDerivAt (unitAvg F) (unitAvg (paramD F) x) x := by
  have b := (paramD_smooth h).continuous
  obtain ⟨C,j⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn b.continuousOn
  have c (y : P) : Continuous (fun t => F (y,t)) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (y,t)) (F' := fun y t => paramD F (y,t))
    (bound := fun _ => C) (μ := volume.restrict (Icc (0:ℝ) 1))
    (Metric.closedBall_mem_nhds x zero_lt_one)
  · exact Filter.Eventually.of_forall fun y => (c y).aestronglyMeasurable
  · exact (c x).integrableOn_Icc
  · exact (b.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy => j (y,t) ⟨hy,ht⟩
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun t y _ => hasParamD h y t

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.paramD_smooth
#print axioms MigrationGeometry.Carrier.Evolution.unitAvg_deriv
