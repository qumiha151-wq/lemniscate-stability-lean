import SolitonClassification.Third.Isolation

/-! # Removing a level and finding the next minimum -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

open Real
/-- Local isolation on every positive-period return over an energy
level suffices to remove that level and keep every bounded spectrum compact. -/
theorem remove_level {c : ℝ} (B : ℝ)
    (isolate : ∀ p∈returns,action p=c → ∀ᶠ q in 𝓝 p,q∈returns → action q=c) :
    IsCompact (energies B \ {c}) := by
  let S := {p | p∈sublevel {p | Canonical p} B ∧ action p≠c}
  have t : S ⊆ {q : Signature | Canonical q ∧ q 0≤B+1} :=
    fun _ e => ⟨e.1.1,(length_estimate e.1.1).trans (add_le_add_left e.1.2 _)⟩
  have k := ((band_bounded _).subset t).isCompact_closure
  suffices w : energies B \ {c}=action '' closure S from
    w.symm ▸ k.image action_analytic.continuous
  apply le_antisymm
  · rw [energies_eq]
    rintro _ ⟨⟨p,i,rfl⟩,e⟩
    exact ⟨p,subset_closure ⟨i,e⟩,rfl⟩
  rintro _ ⟨p,i,rfl⟩
  have a := band_limit (closure_mono t i)
  have l : closure S ⊆ {q | action q≤B} :=
    closure_minimal (fun _ e => e.1.2) (isClosed_le action_analytic.continuous continuous_const)
  refine ⟨⟨l i,attained_return a⟩,fun e => ?_⟩
  obtain ⟨q,j,d⟩ := ((mem_closure_iff_frequently.mp i).and_eventually
    (isolate p a e)).exists
  exact j.2 (d ⟨j.1.1.1,j.1.1.2.1⟩)

theorem above_compact (B : ℝ) : IsCompact (attained ∩ Ioc (36*π) B) := by
  have k := remove_level (c:=36*π) B fun _ => rigid_level
  have w : attained ∩ Ioc (36*π) B=(energies B \ {36*π}) ∩ Ici (36*π) := by
    ext x
    constructor
    · rintro ⟨u,e,l⟩
      exact ⟨⟨⟨l,u⟩,e.ne'⟩,e.le⟩
    · rintro ⟨⟨⟨l,u⟩,e⟩,j⟩
      exact ⟨u,lt_of_le_of_ne j (Ne.symm e),l⟩
  rw [w]
  exact k.inter_right isClosed_Ici

end ClosedSimilarity.Third

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

open Real

theorem double_bound : 36*π < 16*π^2 := by
  nlinarith [Real.pi_gt_three]

theorem double_attained : 16*π^2 ∈ attained := twice

theorem third_level :
    ∃ u : ℝ,36*π < u ∧ u ≤ 16*π^2 ∧ IsLeast (attained ∩ Ioi (36*π)) u := by
  obtain ⟨u,h⟩ := (above_compact (16*π^2)).exists_isLeast
    ⟨_,double_attained,double_bound,le_rfl⟩
  refine ⟨u,h.1.2.1,h.1.2.2,⟨h.1.1,h.1.2.1⟩,?_⟩
  intro y i
  rcases le_total y (16*π^2) with j|j
  · exact h.2 ⟨i.1,i.2,j⟩
  · exact h.1.2.2.trans j

theorem first_three :
    ∃ u : ℝ,36*π < u ∧ u ≤ 16*π^2 ∧
      Minimum.all_levels ∩ Iic u={4*π^2,36*π,u} := by
  obtain ⟨u,a,b,m⟩ := third_level
  have f := Minimum.levels
  rw [←attained_eq] at f ⊢
  refine ⟨u,a,b,?_⟩
  ext t
  constructor
  · rintro ⟨e,j⟩
    rcases le_or_gt t (36*π) with d|d
    · exact (f.le ⟨e,d⟩).elim Or.inl (fun w => Or.inr (Or.inl w))
    · exact Or.inr (Or.inr (le_antisymm j (m.2 ⟨e,d⟩)))
  · rintro (rfl|rfl|rfl)
    · exact ⟨(f.ge (Or.inl rfl)).1,(Minimum.separation.trans a).le⟩
    · exact ⟨(f.ge (Or.inr rfl)).1,a.le⟩
    · exact ⟨m.1.1,mem_Iic.mpr le_rfl⟩

end ClosedSimilarity.Third

#print axioms ClosedSimilarity.Third.remove_level
#print axioms ClosedSimilarity.Third.above_compact
#print axioms ClosedSimilarity.Third.double_bound
#print axioms ClosedSimilarity.Third.double_attained
#print axioms ClosedSimilarity.Third.third_level
#print axioms ClosedSimilarity.Third.first_three
