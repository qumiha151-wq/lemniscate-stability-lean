import SolitonClassification.Reflection.GrowingWindows

/-! # Convergence throughout the phase line for an exact half-turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Oval

open Axes
variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem exact_fit (k : ∀ᶠ j in atTop, (P j).turn=π) :
    TendstoUniformly (fun j => scene (P j) (X j)) (trace a) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε i
  filter_upwards [relation s,Metric.tendstoUniformlyOn_iff.mp (one_lap s) _ i,k]
    with j e u h t
  obtain ⟨n,b⟩ := exists_nat_gt |t|
  have v := walk (f:=fun x => dist (trace a x) (scene (P j) (X j) x))
    u (change s.ratio e) n t (by linarith)
  simpa only [h,spin_pi,neg_add_cancel,norm_zero,zero_mul,mul_zero,add_zero] using v

omit s in
theorem half_fit {P : ℕ → Journey} {X : ℕ → Profile}
    (k : Laps target P (fun _ => 1) (fun _ => 2) X) :
    TendstoUniformly (fun j => scene (P j) (X j)) (trace target) atTop := by
  apply exact_fit k
  filter_upwards [k.rational] with j e
  rw [e.2.2.2];push_cast;ring

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.exact_fit
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.half_fit
