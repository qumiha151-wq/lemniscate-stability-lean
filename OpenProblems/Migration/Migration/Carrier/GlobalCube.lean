import Migration.Carrier.SignedCurrent

/-! # The global cubic curvature estimate with no sum over sign intervals -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

def cube := A.total (fun s => |A.k s|^3)
def forceL1 := A.total (fun s => |A.force s|)

theorem cube_nn : 0 ≤ A.cube := A.total_nn fun _ => by positivity

theorem cubic (h : A.span < π) : A.cube ≤ A.bound * A.forceL1 := by
  have d : Tendsto (fun x => A.bound * A.forceL1 + x * A.total A.cost) (𝓝[>] (0:ℝ))
      (𝓝 (A.bound * A.forceL1)) := by
    simpa only [zero_mul,add_zero,id_eq] using ((tendsto_const_nhds (x := A.bound * A.forceL1)).add
      (tendsto_id.mul (tendsto_const_nhds (x := A.total A.cost)))).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply ge_of_tendsto d
  filter_upwards [self_mem_nhdsWithin] with ε e
  change 0 < ε at e
  have z : A.cube ≤ A.total (fun s => A.rate ε s +
      (A.bound * |A.force s| + ε * A.cost s)) :=
    A.total_mono (A.ck.abs.pow 3) ((A.rate_cont e).add
      ((continuous_const.mul A.cf.abs).add (continuous_const.mul A.cost_cont)))
      (fun s _ => A.signed_estimate e h s)
  rw [A.total_add (g := fun s => A.bound * |A.force s| + ε * A.cost s)
    (A.rate_cont e) ((continuous_const.mul A.cf.abs).add (continuous_const.mul A.cost_cont)),
    A.rate_zero e,zero_add,A.total_mix A.cf.abs A.cost_cont] at z
  exact z

theorem forceL1_sq : A.forceL1 ^2 ≤ A.len * A.loss := by
  simpa only [forceL1,loss,sq_abs] using A.mean_square A.cf.abs

theorem cube_upper (h : A.span < π) :
    A.cube^2 ≤ (A.energy * A.len / (8 * A.margin))^2 * (A.len*A.loss) := by
  have d := pow_le_pow_left₀ A.cube_nn (A.cubic h) 2
  rw [mul_pow] at d
  exact d.trans (mul_le_mul_of_nonneg_left A.forceL1_sq (sq_nonneg _))

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.cubic
#print axioms MigrationGeometry.Carrier.Slice.cube_upper
