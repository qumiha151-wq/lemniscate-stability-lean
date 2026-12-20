import SolitonClassification.Ray.PlaneRay

/-! # Physical displacement from a line with a specified direction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

def off (β s : ℝ) := x.X s - (s:ℂ)*unitDir β

theorem doff (β s : ℝ) : HasDerivAt (x.off β) (x.T s - unitDir β) s := by
  apply ((x.dX s).sub ((hasDerivAt_id' s).ofReal_comp.mul_const (unitDir β))).congr_deriv
  simp

theorem doff3 (β r : ℝ) : HasDerivAt (fun t => x.off β (t^3))
    ((3*r^2:ℝ) • (x.T (r^3) - unitDir β)) r := by
  have k : HasDerivAt (fun t : ℝ => t^3) (3*r^2) r := by
    simpa [Pi.pow_def] using (hasDerivAt_id' r).pow 3
  exact (x.doff β (r^3)).scomp r k

theorem unit_speed {s t : ℝ} (p : s ≤ t) : ‖x.X t - x.X s‖ ≤ t-s := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f' := x.T) (C := 1)
    (fun r _ => (x.dX r).hasDerivWithinAt) (fun r _ => (x.norm_T r).le)
    t (right_mem_Icc.mpr p)
  rwa [one_mul] at h

theorem short {s : ℝ} (p : 0 ≤ s) (β : ℝ) : ‖x.off β s‖ ≤ |x.F 0| + 2*s := by
  have u := x.unit_speed p
  have h := norm_sub_le (x.X s) ((s:ℂ)*unitDir β)
  have z := norm_add_le (x.X s - x.X 0) (x.X 0)
  rw [sub_add_cancel] at z
  have j : ‖x.X 0‖ = |x.F 0| := by simp [X,x.G0]
  rw [j] at z
  rw [norm_mul,unit_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p] at h
  unfold off
  linarith only [z,h,u]

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.doff3
#print axioms ClosedSimilarity.Limits.Ray.Shot.short
