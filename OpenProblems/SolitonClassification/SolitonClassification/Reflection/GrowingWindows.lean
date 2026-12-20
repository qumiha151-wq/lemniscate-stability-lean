import SolitonClassification.Reflection.UnitSpeedEstimate

/-! # Locally uniform convergence, also on growing windows with vanishing accumulated turn error -/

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

def fits (a : ℝ) (P : ℕ → Journey) (X : ℕ → Profile) (n : ℕ → ℕ) :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ t : ℝ, |t|≤1+2*(n j:ℝ) →
    dist (trace a t) (scene (P j) (X j) t)<ε

theorem windows {n : ℕ → ℕ}
    (h : Tendsto (fun j => (n j:ℝ)*(‖spin (P j).turn+1‖*D)) atTop (𝓝 0)) : fits a P X n := by
  intro ε i
  have k := _root_.half_pos i
  filter_upwards [relation s,Metric.tendstoUniformlyOn_iff.mp (one_lap s) _ k,
    h.eventually (gt_mem_nhds k)] with j e u v x b
  have w := walk (f:=fun y => dist (trace a y) (scene (P j) (X j) y))
    u (change s.ratio e) (n j) x b
  apply w.trans
  change (n j:ℝ)*(‖spin (P j).turn+1‖*D)<ε/2 at v
  linarith only [v]

theorem bounded {B : ℝ} {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ t : ℝ, |t|≤B → dist (trace a t) (scene (P j) (X j) t)<ε := by
  obtain ⟨n,k⟩ := exists_nat_gt B
  have v := (loss s).const_mul (n:ℝ)
  rw [mul_zero] at v
  filter_upwards [windows s (n:=fun _ => n) v _ i] with j r t w
  exact r t (by linarith)

theorem local_limit :
    TendstoLocallyUniformly (fun j => scene (P j) (X j)) (trace a) atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε i x
  refine ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith),?_⟩
  filter_upwards [bounded s (B:=|x|+1) i] with j r t v
  exact r t (abs_le.mpr ⟨by linarith [v.1,neg_le_abs x],by linarith [v.2,le_abs_self x]⟩)

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.windows
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.local_limit
