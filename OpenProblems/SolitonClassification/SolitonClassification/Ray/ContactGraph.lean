import SolitonClassification.Ray.FirstContact

/-! # Compactness of the full stopped graph on a compact parameter set -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Window
variable {X : Type} {u : X → ℝ → ℝ} {a B : ℝ} {R : X → ℝ} {x : X} {t : ℝ}
variable [TopologicalSpace X]

theorem safe_closed (c : Continuous (Function.uncurry u)) (a B : ℝ) :
    IsClosed {z : X × ℝ | a≤z.2 ∧ Safe u a B z.1 z.2} := by
  have v (s : ℝ) : IsClosed {z : X × ℝ | |u z.1 (max a (min z.2 s))|≤B} := by
    have h : Continuous (fun z : X × ℝ => (z.1,max a (min z.2 s))) := by fun_prop
    exact isClosed_le (c.comp h).abs continuous_const
  have e : {z : X × ℝ | a≤z.2 ∧ Safe u a B z.1 z.2} =
      {z | a≤z.2} ∩ ⋂ s : ℝ, {z | |u z.1 (max a (min z.2 s))|≤B} := by
    ext z
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]
    exact and_congr_right fun i =>
      ⟨fun h s => h _ ⟨le_max_left _ _,max_le i (min_le_left _ _)⟩,
       fun h s p => by simpa only [min_eq_right p.2,max_eq_right p.1] using h s⟩
  rw [e]
  exact (isClosed_le continuous_const continuous_snd).inter (isClosed_iInter v)

theorem hit_closed (c : Continuous (Function.uncurry u)) (d : Continuous R) (a B : ℝ) :
    IsClosed {z : X × ℝ | Hit u a B R z.1 z.2} := by
  have h := (safe_closed c a B).inter ((isClosed_le continuous_snd (d.comp continuous_fst)).inter
    ((isClosed_eq continuous_snd (d.comp continuous_fst)).union (isClosed_eq c.abs
      (continuous_const (y := B)))))
  convert h using 1
  ext z
  simp only [Hit,mem_Icc,mem_inter_iff,mem_union,mem_ofPred_eq,Function.comp_apply,Function.uncurry]
  tauto

theorem hit_compact {K : Set X} (v : IsCompact K) (c : Continuous (Function.uncurry u))
    (d : Continuous R) (a B : ℝ) :
    IsCompact {z : X × ℝ | z.1∈K ∧ Hit u a B R z.1 z.2} := by
  obtain ⟨M,m⟩ := (v.image d).bddAbove
  have h := (v.prod (isCompact_Icc (a := a) (b := M))).inter_right (hit_closed c d a B)
  convert h using 1
  ext z
  exact ⟨fun p => ⟨⟨p.1,p.2.1.1,p.2.1.2.trans (m (mem_image_of_mem _ p.1))⟩,p.2⟩,
    fun p => ⟨p.1.1,p.2⟩⟩

end Window

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Window.hit_compact
