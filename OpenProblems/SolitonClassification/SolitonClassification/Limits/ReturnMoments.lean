import SolitonClassification.Limits.ReturnArc

/-! # Higher moments of the return arc controlled by the excess length -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem moment_power {Y W : ℝ → ℂ} {s t : ℝ} {j : ℕ}
    (a : Moments Y W s t) : radiiMoment Y W s t (j+1) ≤ radiiMoment Y W s t 1 ^ (j+1) := by
  let r (c : marks Y W s t) := radius W c
  have k : Summable r := by simpa only [pow_one,r] using a.finite 1 le_rfl
  have p (c) : 0≤r c := (radius_pos c.2.2.2).le
  have i := a.finite (j+1) (by omega)
  have b := i.tsum_le_tsum (g:=fun c => (∑' x,r x)^j*r c)
    (fun c => by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (p c) (k.le_tsum c (fun x _ => p x)) j) (p c))
    (k.mul_left _)
  rw [tsum_mul_left,←pow_succ] at b
  simpa only [radiiMoment,r,pow_one] using b

def allowance (L : ℝ) := (L-minLength)/((1-γ)*(2*halfTime))

theorem allowance_pos : 0<(1-γ)*(2*halfTime) :=
  mul_pos (sub_pos.mpr gamma_lt_one) (mul_pos two_pos half_pos)

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem return_budget {L : ℝ} (g : ClosedTrace Y W L) :
    radiiMoment Y W halfTime (-halfTime+L) 1 ≤ allowance L := by
  rw [allowance,le_div_iff₀ allowance_pos]
  have h := a.period_deficit g
  linarith [measureReal_nonneg (μ:=volume) (s:=Ioc (-halfTime) (-halfTime+L) ∩ residual Y W)]

theorem return_moments {L : ℝ} (g : ClosedTrace Y W L) (j : ℕ) :
    radiiMoment Y W halfTime (-halfTime+L) (j+1) ≤ allowance L ^ (j+1) := by
  obtain ⟨l,p,q,_⟩ := a.return_data g
  apply (moment_power (a.moments l.le p q)).trans
  apply pow_le_pow_left₀ _ (a.return_budget g)
  exact tsum_nonneg fun c => (pow_pos (radius_pos c.2.2.2) _).le

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.moment_power
#print axioms ClosedSimilarity.Limits.Chain.return_budget
#print axioms ClosedSimilarity.Limits.Chain.return_moments
