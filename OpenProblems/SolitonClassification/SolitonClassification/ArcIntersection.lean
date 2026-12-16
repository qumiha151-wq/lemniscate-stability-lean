import SolitonClassification.ArcRigidArc
import SolitonClassification.ArcAccumulate
import SolitonClassification.ArcTurns

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images

variable {z w : ℝ → ℂ} {a b L M : ℝ}

theorem label_onto (s : ℝ) {r : ℝ} (p : r≠0) : Function.Surjective (label s r) := by
  intro t
  exact ⟨(t-s)/r,by rw [label,mul_div_cancel₀ _ p,add_sub_cancel]⟩

theorem same_range {s r : ℝ} (p : r≠0) (j : w=z ∘ label s r) :
    Set.range z=Set.range w := by
  rw [j]
  ext u
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨r,h⟩ := label_onto s p t
    exact ⟨r,by simp only [Function.comp_apply,h]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,rfl⟩

/-- An infinite intersection forces coincidence of the complete
arclength parametrizations after one affine change of variable. -/
theorem infinite_overlap (d : Regular z a) (e : Regular w b)
    (p : Function.Periodic z L) (q : Function.Periodic w M) (l : 0<L) (m : 0<M)
    (k : (Set.range z ∩ Set.range w).Infinite) :
    ∃ s r, |r|=b/a ∧ w=z ∘ label s r := by
  obtain ⟨u,v,s,t,hu,hv,g⟩ := accumulate p q l m k
  obtain ⟨r,h,j⟩ := global_alignment d e hu hv g
  refine ⟨s-r*t,r,h,funext fun x => ?_⟩
  rw [j,Function.comp_apply,label]
  congr 1
  ring

theorem infinite_image (d : Regular z a) : (Set.range z).Infinite := by
  intro h
  have f := (isPreconnected_range d.smooth.continuous).isDiscrete_iff_subsingleton.mp h.isDiscrete
  have j : z=fun _ => z 0 := funext fun t => f (Set.mem_range_self t) (Set.mem_range_self 0)
  have a := d.nonzero 0
  rw [j,deriv_const] at a
  exact a rfl

theorem same_or_finite (d : Regular z a) (e : Regular w b)
    (p : Function.Periodic z L) (q : Function.Periodic w M) (l : 0<L) (m : 0<M) :
    Set.range z=Set.range w ∨ (Set.range z ∩ Set.range w).Finite := by
  by_cases k : (Set.range z ∩ Set.range w).Finite
  · exact Or.inr k
  obtain ⟨s,r,h,j⟩ := infinite_overlap d e p q l m k
  have v : 0 < |r| := h.symm ▸ div_pos e.pos d.pos
  exact Or.inl (same_range (abs_pos.mp v) j)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.infinite_overlap
#print axioms ClosedSimilarity.ShapeMoments.Shooting.infinite_image
#print axioms ClosedSimilarity.ShapeMoments.Shooting.same_or_finite
