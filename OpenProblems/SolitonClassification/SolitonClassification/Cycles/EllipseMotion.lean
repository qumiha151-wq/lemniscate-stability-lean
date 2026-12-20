import SolitonClassification.Cycles.ScaledEllipse

/-! # Exact mean trajectories for three independent variations of initial data -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

def modelPath (σ t R r H s : ℝ) := ellipsePoint σ t R (r+H*s)

theorem change_speed {z : Body} {R : ℝ} (h : R≠0) (H w : ℝ) :
    H • vector (1/w) z=vector (R*H/(R*w)) z := by
  rw [mul_div_mul_left _ _ h]
  unfold vector
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem mean_path {σ t R : ℝ} (h : Sign σ) (i : 0<t) (j : 0<R) (r H : ℝ) :
    sampler.Solves force3 arena ⊤ (center (R*H))
      (ellipsePoint σ t R r) (modelPath σ t R r H) := by
  have q (s : ℝ) : 0<(modelPath σ t R r H s).2 := mul_pos j (width_pos i _)
  refine ⟨by rw [modelPath,mul_zero,add_zero],fun s _ => in_arena _ (q s),?_⟩
  intro s _
  rw [averaged _ (q s)]
  have a := (point_d h i R (r+H*s)).scomp s
    (((hasDerivAt_id' s).const_mul H).const_add r)
  rw [mul_one,change_speed j.ne'] at a
  exact a.hasDerivWithinAt

theorem model_end (σ t R r H : ℝ) :
    modelPath σ t R r H 1=ellipsePoint σ t R (r+H) := by rw [modelPath,mul_one]

theorem seed_path {σ t : ℝ} (h : Sign σ) (i : 0<t) (H : ℝ) :
    sampler.Solves force3 arena ⊤ (center H) (start σ t 1) (modelPath σ t 1 0 H) := by
  simpa only [one_mul,point_zero _ _ i] using mean_path h i one_pos 0 H

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.mean_path
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.seed_path
