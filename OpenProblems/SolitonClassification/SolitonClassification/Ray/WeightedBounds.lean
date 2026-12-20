import SolitonClassification.Ray.TemperedPair

/-! # Bounded, uniformly Lipschitz weighted fields on the whole real line -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem weighted_cap {t : ℝ} {x : ℂ × ℂ} (f : ‖x‖ ≤ 3*denom t) :
    ‖(denom t)⁻¹ • x‖ ≤ 3 := by
  have a := denom_pos t
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),inv_mul_le_iff₀ a,mul_comm]
  exact f
namespace Origin

variable {z : Motion} (p : Origin z)
include p

theorem packed_bound (t : ℝ) : ‖packed z t‖ ≤ 6 :=
  (weighted_cap (p.state_bound t)).trans (by norm_num)

theorem velocity_bound (t : ℝ) : ‖velocity z t‖ ≤ 6 := by
  have a := denom_pos t
  have h : ‖(-(2*t)/denom t^2) • state z t‖ ≤ 3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity : 0 < denom t^2),
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul (denom_abs t) (p.state_bound t) (norm_nonneg _) a.le).trans
      (le_of_eq (by ring))
  exact (norm_add_le _ _).trans ((add_le_add (weighted_cap (p.field_bound t)) h).trans (by norm_num))

theorem packed_lip (s t : ℝ) : dist (packed z s) (packed z t) ≤ 6*dist s t := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := velocity z) (fun r _ => (packed_d z r).hasDerivWithinAt)
    (fun r _ => p.velocity_bound r) (mem_univ _) (mem_univ _)

end Origin

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Origin.packed_bound
#print axioms ClosedSimilarity.Limits.Ray.Origin.packed_lip
