import LengthGrowth.ActualFlow.RowsCompact
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : ℝ} {L : ℝ → E →L[ℂ] ℂ} {b : ℝ → ℝ}

/-- The square of the weight is integrable on the positive half-line. -/
private theorem exponential_memLp :
    MemLp (fun s : ℝ => Real.exp (-(1/8)*s)) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
  have eq (s : ℝ) : Real.exp (-(1/8)*s) ^ 2 = Real.exp (-(1/4)*s) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  simp_rw [eq]
  exact integrableOn_exp_mul_Ioi (by norm_num) 0

/-- Exponential localization turns a uniformly bounded continuous family of
scalar functionals into an L² family in the operator norm. -/
theorem weightedRows (hL : Continuous L) (hL₂ : ∀ x, ‖L x‖ ≤ 2)
    (hb : Continuous b) (hdec : ∀ s : ℝ, 0 ≤ s → |b s| ≤ C * Real.exp (-(1/8)*s)) :
    MemLp (fun s => (b s : ℂ) • L s) 2 (volume.restrict (Ioi 0)) := by
  have cont : Continuous (fun s => (b s : ℂ) • L s) :=
    (Complex.continuous_ofReal.comp hb).smul hL
  apply ((exponential_memLp.const_mul C).mul_const 2).mono' cont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (hdec s (le_of_lt hs)) (hL₂ s) (norm_nonneg _)
    ((abs_nonneg _).trans (hdec s (le_of_lt hs)))

theorem weighted_compact (hL : Continuous L) (hL₂ : ∀ x, ‖L x‖ ≤ 2)
    (hb : Continuous b) (hdec : ∀ s : ℝ, 0 ≤ s → |b s| ≤ C * Real.exp (-(1/8)*s)) :
    ∃ T : E →L[ℂ] Lp ℂ 2 (volume.restrict (Ioi 0 : Set ℝ)), IsCompactOperator T ∧
      ∀ v, ⇑(T v) =ᵐ[volume.restrict (Ioi 0)] fun s => (b s : ℂ) * L s v := by
  have h := weightedRows hL hL₂ hb hdec
  refine ⟨lift (h.toLp _),lift_compact _,?_⟩
  intro v
  filter_upwards [lift_apply (h.toLp _) v,h.coeFn_toLp] with s hs hs'
  rw [hs,hs']
  rfl

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.weightedRows
#print axioms LengthGrowth.RotatingFront.Rows.weighted_compact
