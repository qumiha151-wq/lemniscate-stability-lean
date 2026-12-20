import SolitonClassification.Reflection.SmoothBranchLimits

/-! # A uniform least support period for the entire local branch -/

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

namespace Series

variable {a : ℝ} (i : a∈Ioo (0:ℝ) 1)
include i

theorem local_width {ε : ℝ} (b : 0<ε) :
    ∀ᶠ u in near a, ∀ x∈Icc (0:ℝ) 1, |(branch u.1 u.2).arc.w x-baseline a x|<ε := by
  filter_upwards [(series i).2.1.together.eventually (Metric.ball_mem_nhds _ b)] with u c x d
  let z : Interval := ⟨x,d⟩
  have v : ‖piece u.1 u.2-referencePiece a‖<ε := by rwa [←dist_eq_norm]
  have e := (((piece u.1 u.2)-referencePiece a).norm_coe_le_norm z).trans_lt v
  rw [ContinuousMap.sub_apply,referencePiece_apply i.1] at e
  let w := (piece u.1 u.2 z-reference a (quarterMass a) z)
  rw [Journey.arc,(Hits.w_match _ _).agrees d,←Real.norm_eq_abs]
  exact ((norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans (norm_snd_le w))).trans_lt e

theorem local_order :
    ∀ᶠ u in near a, ∀ x y : ℝ, 0≤x → x≤y → y≤1 →
      (branch u.1 u.2).arc.w x=(branch u.1 u.2).arc.w 1 →
      (branch u.1 u.2).arc.w y≠(branch u.1 u.2).arc.w 0 := by
  have b : a^2<1 := pow_lt_one₀ i.1.le i.2 (by decide)
  filter_upwards [local_width i (show 0<(1-a^2)/4 by linarith)] with u e x y m n l p q
  have x1 : x∈Icc (0:ℝ) 1 := ⟨m,n.trans l⟩
  have y1 : y∈Icc (0:ℝ) 1 := ⟨m.trans n,l⟩
  have r := baseline_anti i x1 y1 n
  have k := (abs_lt.mp (e x x1)).1
  have z := (abs_lt.mp (e y y1)).2
  have t := (abs_lt.mp (e 1 (right_mem_Icc.mpr zero_le_one))).2
  rw [baseline_one i] at t
  rw [(branch u.1 u.2).w_zero] at q
  linarith

theorem primitive_near : ∀ᶠ u in near a, (branch u.1 u.2).Primitive := by
  filter_upwards [local_order i] with u r
  let p := branch u.1 u.2
  apply p.first_period
  intro x y h l k
  have c : p.parameter (p.length/2)=1 := by rw [←p.clock_one,Journey.parameter,p.clock.symm_apply_apply]
  simp only [Function.comp_apply,c,p.parameter_zero]
  apply r
  · simpa only [p.parameter_zero] using p.parameter.monotone h
  · exact p.parameter.monotone l
  simpa only [c] using p.parameter.monotone k

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.primitive_near
