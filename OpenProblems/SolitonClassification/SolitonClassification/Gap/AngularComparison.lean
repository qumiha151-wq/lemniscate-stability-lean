import SolitonClassification.Gap.ComplexComparison

/-! # Control a complex increment without dividing by the size of the total turn -/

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


theorem increasing : Monotone s.dial :=
  (strictMono_of_deriv_pos fun t => by rw [(s.dial_d t).deriv];exact mul_pos (s.sp t) (d.positive t)).monotone

theorem full : s.dial s.l-s.dial 0=|s.α| := by
  rw [←s.dial_inc,abs_of_nonneg (sub_nonneg.mpr (d.increasing s.lp.le))]

theorem compare {F f : ℝ → ℂ} {B x : ℝ} (a : 0≤B) (i : x∈Icc 0 s.l)
    (h : ∀ t, HasDerivAt F ((s.dU t:ℂ)*f t) t) (v : ∀ t∈Icc 0 s.l, ‖f t‖≤B) :
    ‖F x-F 0‖≤3*B* |s.α| := by
  rw [←d.full]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_right (show s.dial x≤s.dial s.l from d.increasing i.2) (s.dial 0))
    (mul_nonneg (by norm_num : (0:ℝ)≤3) a))
  apply complex_interval h s.dial_d _ i.1
  intro t p
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Support.dU,abs_mul,abs_of_pos (s.sp t),d.clock]
  have k := mul_le_mul_of_nonneg_left (v t ⟨p.1,p.2.trans i.2⟩)
    (mul_pos (s.sp t) (mul_pos (by norm_num : (0:ℝ)<3) (d.positive t))).le
  linarith only [k]

theorem varies_E {B : ℝ} (v : 0≤B) (h : ∀ t, s.scale* ‖s.force t‖≤B)
    {x : ℝ} (p : x∈Icc 0 s.l) : ‖s.E x-s.E 0‖≤3*B* |s.α| := by
  apply d.compare (f := fun t => s.scale*s.force t) v p
  · intro t
    rw [←mul_assoc]
    exact d.rate_E _
  · intro t _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.scale_pos]
    exact h _

end Directed

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.compare
#print axioms ClosedSimilarity.Limits.Selected.Gap.Directed.varies_E
