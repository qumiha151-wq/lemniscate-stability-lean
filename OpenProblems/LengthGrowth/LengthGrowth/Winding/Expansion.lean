import LengthGrowth.Winding.Period

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L C ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

variable {f : ℂ → ℝ}

def loss (C L ε : ℝ) := L*tolerance C L ε + 72*C*tail L

theorem Approximation.expansion (h : Approximation K P C L ε k X T)
    (hc : Continuous K) (hf : Test f) :
    |L*((∫ z in (0:ℝ)..1, f (X z)) - uniform f) - correction K P f (-L)| ≤
      loss C L ε := by
  have hp := h.pos
  let Y (z : ℝ) := profile K P (-L) (L*z)
  let Z (z : ℝ) := circle (-L+L*z)
  have cx : Continuous (fun z => f (X z)) := hf.cont.comp h.toArc.cont
  have cy : Continuous (fun z => f (Y z)) := hf.cont.comp
    ((h.model.profile_cont hc (-L)).comp (continuous_const.mul continuous_id'))
  have cz : Continuous (fun z => f (Z z)) := hf.cont.comp
    (circle_cont.comp (continuous_const.add (continuous_const.mul continuous_id')))
  have d : Continuous (fun z => f (X z) - f (Y z)) := cx.sub cy
  have e : |(∫ z in (0:ℝ)..1, f (X z)) - (∫ z in (0:ℝ)..1, f (Y z))| ≤
      tolerance C L ε := by
    rw [← intervalIntegral.integral_sub (cx.intervalIntegrable _ _) (cy.intervalIntegrable _ _)]
    simpa only [sub_zero,one_mul] using (uniform_integral d zero_le_one
      (fun z hz => (hf _ _).trans (h.rotation hc hz)))
  have y : L * ((∫ z in (0:ℝ)..1, f (Y z)) - (∫ z in (0:ℝ)..1, f (Z z))) =
      ∫ s in (0:ℝ)..L, change K P f (-L) s := by
    rw [← intervalIntegral.integral_sub (cy.intervalIntegrable _ _) (cz.intervalIntegrable _ _)]
    change L * (∫ z in (0:ℝ)..1, change K P f (-L) (L*z)) = _
    rw [intervalIntegral.integral_comp_mul_left _ hp.ne',mul_zero,mul_one,smul_eq_mul,
      ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have u := intervalIntegral.integral_Ioi_sub_Ioi
    (h.model.change_bound hc hf (-L) le_rfl).1 hp.le
  have d₀ : L*((∫ z in (0:ℝ)..1, f (X z)) - uniform f) - correction K P f (-L) =
      L*((∫ z in (0:ℝ)..1, f (X z)) - (∫ z in (0:ℝ)..1, f (Y z))) -
      ∫ s in Ioi L, change K P f (-L) s := by
    unfold correction
    rw [← hf.exact_turn hp]
    unfold Z at y
    linarith only [u,y]
  rw [d₀]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hp]
  exact (add_le_add (mul_le_mul_of_nonneg_left e hp.le)
    (h.model.change_bound hc hf (-L) hp.le).2).trans (le_of_eq (by unfold loss; ring))

def defect_total (P : ℝ → ℂ) := ∫ s in Ioi (0:ℝ), defect (P s)

theorem correction_defect (K : ℝ → ℝ) (P : ℝ → ℂ) (q : ℝ) :
    correction K P defect q = defect_total P := by
  unfold correction remainder change
  rw [defect_mean]
  simp [defect_total,defect,profile_norm,circle_norm]

theorem Approximation.defect_error (h : Approximation K P C L ε k X T)
    (hc : Continuous K) :
    |L * (∫ z in (0:ℝ)..1, defect (X z)) - defect_total P| ≤ loss C L ε := by
  simpa only [correction_defect,defect_mean,sub_zero] using h.expansion hc defect_test

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Approximation.expansion
#print axioms LengthGrowth.Winding.correction_defect
#print axioms LengthGrowth.Winding.Approximation.defect_error
