import SolitonClassification.ArcUnique

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {b : B} {f g : ℝ → E} {s t u : ℝ}

theorem both_deriv {v : E} (p : ℝ → Prop) [DecidablePred p] (d : HasDerivAt f v u)
    (e : HasDerivAt g v u) (h : f u=g u) :
    HasDerivAt (fun x => if p x then f x else g x) v u := by
  let z : ℝ → E := fun x => if p x then f x else g x
  have a : z u=f u := by simp [z,h]
  have r : HasDerivWithinAt z v {x | p x} u :=
    d.hasDerivWithinAt.congr (fun x hx => if_pos hx) a
  have l : HasDerivWithinAt z v {x | ¬p x} u :=
    e.hasDerivWithinAt.congr (fun x hx => if_neg hx) (a.trans h)
  have eq : {x | p x} ∪ {x | ¬ p x} = univ := by ext;simp [em]
  have w := r.union l
  rw [eq,hasDerivWithinAt_univ] at w
  exact w

theorem Walk.join (a : Walk b f s u) (d : Walk b g u t) (e : f u=g u) :
    ∃ z : ℝ → E, z s=f s ∧ z t=g t ∧ Walk b z s t := by
  let A := uIcc s u
  let D := uIcc u t
  let z := fun x => if infDist x A ≤ infDist x D then f x else g x
  have j {x} (h : x∈A) (w : x∈D) : f x=g x :=
    (a.sub right_mem_uIcc h).unique (d.sub left_mem_uIcc w) e
  have l {x} (h : x∈A) : z x=f x := if_pos <| by
    rw [infDist_zero_of_mem h]
    exact infDist_nonneg
  have r {x} (h : x∈D) : z x=g x := by
    by_cases w : x∈A
    · exact (l w).trans (j w h)
    · apply if_neg
      rw [infDist_zero_of_mem h]
      exact not_le.mpr ((isCompact_uIcc.isClosed.notMem_iff_infDist_pos
        ⟨s,left_mem_uIcc⟩).mp w)
  refine ⟨z,l left_mem_uIcc,r right_mem_uIcc,fun x hx => ?_⟩
  have c : x∈A ∪ D := uIcc_subset_uIcc_union_uIcc hx
  by_cases h : x∈A
  · rw [l h]
    by_cases w : x∈D
    · exact both_deriv (fun y => infDist y A ≤ infDist y D) (a x h)
        (by rw [j h w];exact d x w) (j h w)
    · apply (a x h).congr_of_eventuallyEq
      have v : infDist x A < infDist x D := by
        rw [infDist_zero_of_mem h]
        exact (isCompact_uIcc.isClosed.notMem_iff_infDist_pos ⟨t,right_mem_uIcc⟩).mp w
      filter_upwards [(isOpen_lt (continuous_infDist_pt A) (continuous_infDist_pt D)).mem_nhds v] with y hy
      exact if_pos (le_of_lt hy)
  · have w := c.resolve_left h
    rw [r w]
    apply (d x w).congr_of_eventuallyEq
    have v : infDist x D < infDist x A := by
      rw [infDist_zero_of_mem w]
      exact (isCompact_uIcc.isClosed.notMem_iff_infDist_pos ⟨s,left_mem_uIcc⟩).mp h
    filter_upwards [(isOpen_lt (continuous_infDist_pt D) (continuous_infDist_pt A)).mem_nhds v] with y hy
    exact if_neg (not_le.mpr hy)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Walk.join
