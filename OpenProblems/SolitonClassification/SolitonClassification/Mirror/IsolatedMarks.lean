import SolitonClassification.Mirror.RealAxis

/-! # Every closing solution in the fixed marking neighbourhood has the selected initial data -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

abbrev localAt (n : ℕ) (a : ℝ) := (atTop : Filter ℕ) ×ˢ 𝓝 (a,elapsedAt n a)
def UniqueNear (σ : ℝ) (n : ℕ) (a : ℝ) (u H : Data ℝ) :=
  ∀ᶠ v in localAt n a, ∀ z, Closes σ n v.1 v.2.1 v.2.2 z →
    v.2.1=u v.1 ∧ v.2.2=H v.1

variable {σ a r : ℝ} {n N : ℕ} {g : Heights} {Z : Pieces} {u H : Data ℝ}

theorem Patch.isolated (w : Patch σ n N g Z a) (h : Sign σ) (b : 0<r)
    (x : ∀ j : ℕ, H j=g (u j) j)
    (k : ∀ᶠ j : ℕ in atTop, ∀ t∈Metric.ball a r, reading Z t j=0 → t=u j) :
    UniqueNear σ n a u H := by
  have y : ∀ᶠ v in 𝓝 (a,elapsedAt n a), v.1∈Metric.ball a r :=
    (continuous_fst.tendsto _).eventually (Metric.ball_mem_nhds _ b)
  have e := (continuous_fst.tendsto (a,elapsedAt n a)).eventually w.smooth
  filter_upwards [(k.and ((eventually_ge_atTop N).and (eventually_gt_atTop 0))).prod_mk
    (w.unique.and (y.and e))] with v p z c
  have m : (N:Index)≤v.1 := by exact_mod_cast p.1.2.1
  have d : v.2.2=g v.2.1 v.1 := p.2.1 _ m _ c.1
  have l := c.1.solves
  rw [d] at l
  have s := (p.2.2.2.hit _ m).solves
  have f := Sampler.Solves.unique s l region_open field_cd (right_mem_Icc.mpr zero_le_one)
  have r₁ : reading Z v.2.1 v.1=0 := by
    rw [reading,last_eq,f]
    exact c.defect_zero h p.1.2.2
  have a₁ := p.1.1 _ p.2.2.1 r₁
  exact ⟨a₁,by rw [x,←a₁,d]⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Patch.isolated
