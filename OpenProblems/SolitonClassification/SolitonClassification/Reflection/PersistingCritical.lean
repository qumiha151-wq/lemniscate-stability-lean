import SolitonClassification.Reflection.FiniteSlope

/-! # The unique critical point of the limiting law persists on the actual canonical branch -/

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

namespace Fold
open Series

def center := Classical.choose minimum.exists

theorem center_bounds : center∈Ioo (0:ℝ) 1 := (Classical.choose_spec minimum.exists).1
theorem bottom_eq : angle center=bottom := (Classical.choose_spec minimum.exists).2
theorem tilt_zero : tilt center=0 := by
  have h := angle_square center
  rw [bottom_eq,sub_self,mul_zero,eq_comm,mul_eq_zero,or_iff_right K_pos.ne',sq_eq_zero_iff] at h
  exact h

theorem critical_roots :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 center) ∧ ∀ᶠ j in atTop, slopeAt j (u j)=0 := by
  obtain ⟨A,h,p⟩ := slope_series center_bounds
  let F (v : ℝ × ℝ) := A v.2
  have g : ∀ᶠ v in 𝓝 ((0:ℝ),center), ContDiffAt ℝ ∞ F v := by
    filter_upwards [(continuous_snd.tendsto ((0:ℝ),center)).eventually h] with v b
    exact b.1.comp v contDiffAt_snd
  have n : Shooting.slope F 0 center ⊤≠0 := by
    refine Shooting.simple g.self_of_nhds (h.mono fun _ b => b.2.symm)
      (tilt_d center_bounds.1).differentiableAt.hasDerivAt (tilt_negative center_bounds).ne
  obtain ⟨N,G,r,c,_,_,e,k⟩ := Shooting.fixed (T:=0) g n
    (h.self_of_nhds.2.symm.trans tilt_zero)
  let u (j : ℕ) := G 0 j
  have v : Tendsto u atTop (𝓝 center) := by
    rw [←e]
    exact ((G 0).continuous.tendsto _).comp ENat.tendsto_natCast_nhds_top
  refine ⟨u,v,?_⟩
  filter_upwards [(tendsto_id.prodMk v).eventually p,eventually_ge_atTop N] with j y i
  change slopeAt j (u j)=A (u j) j at y
  rw [y]
  exact (k.self_of_nhds.2 j (by exact_mod_cast i)).equation

end Fold

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Fold.critical_roots
