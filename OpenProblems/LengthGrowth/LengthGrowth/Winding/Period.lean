import LengthGrowth.Winding.Rotation

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L C ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

variable {f : ℂ → ℝ}

/-- Excess over the circular arc with the same phase at infinity. -/
def change (K : ℝ → ℝ) (P : ℝ → ℂ) (f : ℂ → ℝ) (q s : ℝ) :=
  f (profile K P q s) - f (circle (q+s))

def remainder (f : ℂ → ℝ) (q : ℝ) :=
  ∫ s in q..0, f (circle s) - uniform f

/-- The bounded, periodic next term in the arclength integral. -/
def correction (K : ℝ → ℝ) (P : ℝ → ℂ) (f : ℂ → ℝ) (q : ℝ) :=
  (∫ s in Ioi (0:ℝ), change K P f q s) + remainder f q

theorem Test.periodic (hf : Test f) (K : ℝ → ℝ) (P : ℝ → ℂ) :
    Function.Periodic (correction K P f) (2*Real.pi) := by
  intro q
  have sp : Function.Periodic spin (2*Real.pi) := by
    intro x
    unfold spin
    push_cast
    rw [add_mul,Complex.exp_periodic]
  have h : change K P f (q + 2*Real.pi) = change K P f q := by
    funext x
    unfold change profile
    rw [add_right_comm q _ (theta K x),sp,add_right_comm q _ x,circle_period]
  have g : Continuous (fun s => f (circle s) - uniform f) :=
    (hf.cont.comp circle_cont).sub continuous_const
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (g.intervalIntegrable q (q+2*Real.pi)) (g.intervalIntegrable (q+2*Real.pi) 0)
  rw [integral_centered f hf.cont,zero_add] at e
  unfold correction remainder
  rw [h,e]

theorem RoundEnd.change_bound (r : RoundEnd K P C) (hc : Continuous K)
    (hf : Test f) (q : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (change K P f q) (Ioi x) ∧
    |∫ s in Ioi x, change K P f q s| ≤ 8*(9*C)*Winding.tail x := by
  have he : Continuous (change K P f q) := (hf.cont.comp
    (r.profile_cont hc q)).sub (hf.cont.comp (circle_cont.comp (continuous_const.add continuous_id')))
  exact integral_tail he (fun s hs => (hf _ _).trans (r.profile_gap hc _ hs)) hx

theorem RoundEnd.correction_bound (r : RoundEnd K P C) (hc : Continuous K)
    (hf : Test f) (q : ℝ) :
    |correction K P f q| ≤ 72*C + 4*Real.pi := by
  unfold correction
  apply (abs_add_le _ _).trans
  apply add_le_add _ (hf.arc q)
  exact (r.change_bound hc hf q le_rfl).2.trans (le_of_eq (by simp [Winding.tail]; ring))

theorem Test.exact_turn (hf : Test f) (hp : 0 < L) :
    L * ((∫ z in (0:ℝ)..1, f (circle (-L+L*z))) - uniform f) = remainder f (-L) := by
  let g (s : ℝ) := f (circle s) - uniform f
  have hc : Continuous (fun z : ℝ => f (circle (L*(z-1)))) :=
    hf.cont.comp (circle_cont.comp (continuous_const.mul (continuous_id'.sub continuous_const)))
  have e : (∫ z in (0:ℝ)..1, f (circle (L*(z-1)))) - uniform f =
      ∫ z in (0:ℝ)..1, g (L*(z-1)) := by
    unfold g
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul]
  simp_rw [show ∀ z, -L + L*z = L*(z-1) by intro z; ring]
  rw [e, intervalIntegral.integral_comp_sub_right (fun z => g (L*z)) 1,
    intervalIntegral.integral_comp_mul_left g hp.ne',sub_self,mul_zero,smul_eq_mul,
    zero_sub,mul_neg_one,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rfl

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Test.periodic
#print axioms LengthGrowth.Winding.RoundEnd.correction_bound
#print axioms LengthGrowth.Winding.Test.exact_turn
