import SolitonClassification.Reflection.AveragedReference

/-! # Replacing the distant tail by its limiting value costs arbitrarily little in norm -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {E : Type} [NormedAddCommGroup E] {z : Path E}

def early (N : ℕ) (z : Path E) : Path E where
  toFun p := if p.1<(N:Index) then z p else 0
  continuous_toFun := by
    apply continuous_family
    · intro n
      by_cases v : n<(N:Index)
      · simp only [v,if_true]
        exact z.continuous.comp (continuous_const.prodMk continuous_id')
      simp only [v,if_false];exact continuous_const
    intro t
    simp only [not_top_lt,if_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop N)] with p v
    have j : (N:Index)≤(p.1:Index) := by exact_mod_cast v
    rw [if_neg j.not_gt]

theorem early_zero (z : Path E) (N : ℕ) (n : Index) (h : (N:Index)≤n) (t : Interval) :
    early N z (n,t)=0 := if_neg h.not_gt

theorem early_limit (h : ∀ t, z (⊤,t)=0) :
    Tendsto (fun N : ℕ => early N z) atTop (𝓝 z) := by
  have w : z.curry ⊤=0 := by ext t;exact h t
  have k := ((z.curry.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top).norm
  rw [w,norm_zero] at k
  apply Metric.tendsto_nhds.mpr
  intro ε i
  obtain ⟨N,v⟩ := eventually_atTop.1 (k.eventually_lt_const (show 0<ε/2 by positivity))
  filter_upwards [eventually_ge_atTop N] with M m
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (show ε/2<ε from half_lt_self i)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  rintro ⟨n,t⟩
  rw [ContinuousMap.sub_apply]
  by_cases b : n<(M:Index)
  · simp only [early,ContinuousMap.coe_mk,b,if_true,sub_self,norm_zero];positivity
  rw [early_zero _ _ _ (le_of_not_gt b),zero_sub,norm_neg]
  induction n using ENat.recTopCoe with
  | top => rw [h,norm_zero];positivity
  | coe n =>
    have l : M≤n := by exact_mod_cast le_of_not_gt b
    exact ((z.curry n).norm_coe_le_norm t).trans (v n (m.trans l)).le

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.early_zero
#print axioms ClosedSimilarity.Limits.Selected.Family.early_limit
