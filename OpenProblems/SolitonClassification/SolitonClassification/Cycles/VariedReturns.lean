import SolitonClassification.Cycles.OrbitReturns

/-! # Return identities as the two structural parameters or the observation time varies -/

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

variable {F : MapFamily} {σ t : ℝ} {k : ℕ} (h : Sign σ) (i : 0<t)
    (v : ReturnsAt F (launch σ t k))
include h i v

theorem ratio_rule :
    ∀ᶠ a in 𝓝 t, endMap F ⊤ (launch σ a k)=start σ a 1 := by
  have c : Continuous (fun a => launch σ a k) := by
    unfold launch center start
    exact ((elapsed_c _).prodMk continuous_const).prodMk continuous_const |>.prodMk
      ((continuous_const.prodMk (continuous_const.mul (continuous_const.mul continuous_id'))).prodMk
        continuous_const)
  filter_upwards [(c.tendsto t).eventually v.2.limit,lt_mem_nhds i] with a l p
  have u := l _ (seed_path h p (elapsedAt (2*k) a))
  rw [model_end,point_return _ _ p,point_zero _ _ p] at u
  exact u.symm

theorem scale_rule :
    ∀ᶠ R in 𝓝 (1:ℝ), endMap F ⊤ (scaleData σ t k R)=start σ t R := by
  have c : Continuous (scaleData σ t k) := by unfold scaleData center start;fun_prop
  have q := c.tendsto 1
  rw [show scaleData σ t k 1=launch σ t k by rw [scaleData,one_mul,launch]] at q
  filter_upwards [q.eventually v.2.limit,lt_mem_nhds one_pos] with R l p
  have a := mean_path h i p 0 (elapsedAt (2*k) t)
  rw [point_zero _ _ i] at a
  have u := l _ a
  rw [model_end,point_return _ _ i,point_zero _ _ i] at u
  exact u.symm

theorem time_rule :
    ∀ᶠ s in 𝓝 (elapsedAt (2*k) t),
      endMap F ⊤ (center s,start σ t 1)=ellipsePoint σ t 1 s := by
  have c : Continuous (fun s => (center s,start σ t 1)) := by unfold center;fun_prop
  filter_upwards [(c.tendsto _).eventually v.2.limit] with s l
  have u := l _ (seed_path h i s)
  rw [model_end,zero_add] at u
  exact u.symm

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.ratio_rule
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.scale_rule
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.time_rule
