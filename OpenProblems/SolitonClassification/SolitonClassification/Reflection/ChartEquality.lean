import SolitonClassification.Reflection.CanonicalBranch

/-! # Local reflected solutions agree with the canonical branch on a rectangle -/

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

variable {a : ℝ} {g A : Heights} {Z : Pieces} {N : ℕ}
    (w : ∀ᶠ t in 𝓝 a, Turning g Z A N t)
include w

theorem height_limit :
    Tendsto (fun x : ℕ × ℝ => g x.2 x.1) (near a) (𝓝 (quarterMass a)) := by
  have h := w.self_of_nhds.arcs
  rw [←h.graph]
  exact (h.height.continuousAt.tendsto.comp tendsto_snd).eval
    (ENat.tendsto_natCast_nhds_top.comp tendsto_fst)

omit w in
def Chart (g : Heights) (Z : Pieces) (j : ℕ) (t : ℝ) :=
  Chosen j t (branch j t) ∧ (branch j t).H=g t j ∧ (branch j t).z=slice (Z t) j

theorem on_chart : ∀ᶠ x in near a, Chart g Z x.1 x.2 := by
  obtain ⟨r,c,b,o,d⟩ := local_separation w.self_of_nhds.arcs.ratio
  have v := (height_limit w).dist ((mass_cont.tendsto a).comp tendsto_snd)
  rw [dist_self] at v
  filter_upwards [d,v.eventually (gt_mem_nhds b),
    ((eventually_ge_atTop N).and (eventually_gt_atTop 0)).prod_mk w] with x y n m
  have h := m.2.arcs.arc x.1 (by exact_mod_cast m.1.1)
  let p : Journey := ⟨x.1,m.1.2,x.2,g x.2 x.1,slice (Z x.2) x.1,h⟩
  have k : Chosen x.1 x.2 p := by
    refine ⟨rfl,rfl,fun t => ?_,fun H z l u => ?_⟩
    · change slice (Z x.2) x.1 t=slice (Z x.2) x.1 (clip t)
      rw [slice,slice,clip_val]
    have s := y _ _ (lt_of_le_of_lt u n) n _ _ l.solves h.solves
    rw [h.hit,l.hit,sub_zero,norm_zero] at s
    by_contra e
    exact (mul_pos o (norm_pos_iff.mpr (sub_ne_zero.mpr e))).not_ge s
  rw [Chart,k.canonical]
  exact ⟨k,rfl,rfl⟩

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.height_limit
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.on_chart
