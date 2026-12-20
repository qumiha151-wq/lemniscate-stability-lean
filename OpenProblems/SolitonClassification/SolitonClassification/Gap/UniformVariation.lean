import SolitonClassification.Gap.ScaledCost

/-! # The mass varies by o(1) and the signed impulse by o(ν) at bounded total turn. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

namespace Directed
variable {s : Support} (d : Directed s)
include d

theorem meter : StrictMono s.meter := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(s.meter_d t).deriv]
  exact mul_pos (s.sp t) (d.measured t)

theorem varies {F u : ℝ → ℝ} {B : ℝ} (v : 0≤B)
    (h : ∀ t, HasDerivAt F (s.σ t*u t) t) (p : Function.Periodic F s.l)
    (q : ∀ t, u t≤B*s.price t) (x : ℝ) :
    |F x-F 0|≤B*(320*ceiling* |s.α|) := by
  rw [←d.advance]
  apply one_sided s.lp p h s.meter_d d.meter.monotone v
  intro t
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (q t) (s.sp t).le

theorem mass_variation (t : ℝ) :
    |s.mass t-s.mass 0|≤s.tollL*(320*ceiling* |s.α|) := by
  apply d.varies s.tollL_pos.le s.mass_d s.mass_period _ t
  exact fun x => (le_abs_self _).trans ((d.mass_error x).trans
    ((s.compareL x).trans (mul_le_mul_of_nonneg_left (d.controls x) s.tollL_pos.le)))

theorem impulse_variation (t : ℝ) :
    |s.impulse t-s.impulse 0|≤s.tollJ*s.ν*(320*ceiling* |s.α|) := by
  have a := (mul_pos s.tollJ_pos s.νp).le
  have q (x) : |s.vI x-s.W x*(s.p.b*γ)|≤s.tollJ*s.ν*s.price x :=
    (d.impulse_error x).trans ((s.compareJ x).trans
      (mul_le_mul_of_nonneg_left (d.controls x) a))
  rcases le_total s.p.b 0 with i|i
  · apply d.varies a s.impulse_d s.impulse_period _ t
    intro x
    have f := mul_nonpos_of_nonneg_of_nonpos (d.wp x).le (mul_nonpos_of_nonpos_of_nonneg i γ_pos.le)
    linarith only [f,(abs_le.mp (q x)).2]
  · have r (x) : HasDerivAt (fun y => -s.impulse y) (s.σ x*(-s.vI x)) x := by
      rw [mul_neg];exact (s.impulse_d x).neg
    rw [←abs_neg,neg_sub,←neg_sub_neg (s.impulse t)]
    apply d.varies a r (fun x => congrArg Neg.neg (s.impulse_period x)) _ t
    intro x
    have f := mul_nonneg (d.wp x).le (mul_nonneg i γ_pos.le)
    linarith only [f,(abs_le.mp (q x)).1]

end Directed

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.mass_variation
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.impulse_variation
