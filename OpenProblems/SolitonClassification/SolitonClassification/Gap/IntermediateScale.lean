import SolitonClassification.Gap.FluxLimit

/-! # Decay of the actual generator on the intermediate stress scale. -/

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

open Exponential

def floor (p : Circuit) := √p.minimumStress
def separation (p : Circuit) := p.H⁻¹/floor p^3

theorem cube_pitch (p : Circuit) : |p.b|^6*p.H^2 ≤ Decay.K := by
  have h := (Decay.orbit p.ap p.z).1 p.o
  rw [←Radius.size_sq] at h
  have k : |p.b| ≤ |p.b|/p.a := by
    exact le_div_iff₀ p.ap |>.mpr ((mul_le_of_le_one_right (abs_nonneg _) p.a_le))
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) k 6)
    (sq_nonneg _)) (h.trans (mul_le_of_le_one_right Decay.K_pos.le p.a_le))

theorem normalized_pitch (p : Circuit) (h : 0<floor p) :
    (|p.b|/floor p)^6 ≤ Decay.K*separation p^2 := by
  have v := p.Hp
  unfold separation
  rw [div_pow,div_pow,←pow_mul,show 3*2=6 by decide,←mul_div_assoc,inv_pow,
    ←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos v)).mpr (cube_pitch p))
    (by positivity)

structure Intermediate (p : ℕ → Circuit) : Prop where
  pos : ∀ n, 0<floor (p n)
  thin : Tendsto (fun n => floor (p n)) atTop (𝓝 0)
  scale : Tendsto (fun n => separation (p n)) atTop (𝓝 0)

namespace Intermediate
variable {p : ℕ → Circuit} (b : Intermediate p)
include b

theorem pitch : Tendsto (fun n => |(p n).b|/floor (p n)) atTop (𝓝 0) := by
  have w := (b.scale.pow 2).const_mul Decay.K
  norm_num at w
  apply tendsto_order.2
  constructor
  · intro x h
    exact Eventually.of_forall fun n => h.trans_le (div_nonneg (abs_nonneg _) (b.pos _).le)
  · intro x h
    filter_upwards [w.eventually (gt_mem_nhds (pow_pos h 6))] with n v
    by_contra! e
    exact (not_lt_of_ge ((pow_le_pow_left₀ h.le e 6).trans (normalized_pitch _ (b.pos n)))) v

theorem small : Tendsto (fun n => |(p n).b|) atTop (𝓝 0) := by
  have h := b.pitch.mul b.thin
  rw [mul_zero] at h
  exact h.congr fun n => div_mul_cancel₀ _ (b.pos n).ne'

end Intermediate

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.normalized_pitch
#print axioms ClosedSimilarity.Limits.Selected.Gap.Intermediate.pitch
