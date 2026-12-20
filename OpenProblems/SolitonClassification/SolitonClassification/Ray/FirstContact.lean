import SolitonClassification.Ray.SliceMiranda

/-! # Stopping at the first exit or the terminal section -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Window

def Safe {X : Type} (u : X → ℝ → ℝ) (a B : ℝ) (x : X) (t : ℝ) :=
  ∀ r∈Icc a t, |u x r|≤B

def Hit {X : Type} (u : X → ℝ → ℝ) (a B : ℝ) (R : X → ℝ) (x : X) (t : ℝ) :=
  t∈Icc a (R x) ∧ Safe u a B x t ∧ (t=R x ∨ |u x t|=B)

variable {X : Type} {u : X → ℝ → ℝ} {a B : ℝ} {R : X → ℝ} {x : X} {t : ℝ}

theorem hit_exists (c : Continuous (u x)) (i : a≤R x) (v : |u x a|<B) :
    ∃ t, Hit u a B R x t := by
  let S := Icc a (R x) ∩ {t | B≤|u x t|}
  by_cases h : S.Nonempty
  · have k : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const c.abs)
    obtain ⟨t,⟨j,z⟩,m⟩ := k.exists_isMinOn h continuousOn_id
    have b (r) (p : r∈Icc a t) : |u x r|≤B := by
      by_contra! l
      obtain ⟨y,q,e⟩ := intermediate_value_Icc p.1 c.abs.continuousOn
        (show B∈Icc |u x a| |u x r| from ⟨v.le,l.le⟩)
      have w : t≤y := m (show y∈S from ⟨⟨q.1,q.2.trans (p.2.trans j.2)⟩,e.ge⟩)
      have f := le_antisymm q.2 (p.2.trans w)
      exact l.ne (f ▸ e.symm)
    exact ⟨t,j,b,Or.inr (le_antisymm (b t (right_mem_Icc.mpr j.1)) z)⟩
  · refine ⟨R x,right_mem_Icc.mpr i,fun r j => ?_,Or.inl rfl⟩
    exact (not_le.mp (fun e => h ⟨r,j,e⟩)).le

end Window

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Window.hit_exists
