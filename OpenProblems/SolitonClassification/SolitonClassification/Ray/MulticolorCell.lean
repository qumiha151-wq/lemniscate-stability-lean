import SolitonClassification.Ray.GridDegree

/-! # A cell whose vertices see both values of every boundary label -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type} [DecidableEq ι]

theorem pick (N : ℕ) (S : List ι) (f : Field ι) (x : Grid ι)
    (v : ∀ i∈S, x i=0) (d : S.Nodup) (a : box N S f x≠0) :
    ∃ y : Grid ι, f y≠0 ∧ (∀ i∈S, y i<N) ∧ ∀ i∉S, y i=x i := by
  induction S generalizing x with
  | nil => exact ⟨x,a,by simp,fun _ _ => rfl⟩
  | cons i S ih =>
    obtain ⟨b,k⟩ := List.nodup_cons.mp d
    simp only [box,line] at a
    obtain ⟨m,h,z⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
    have j (r) (p : r∈S) : move x i m r=0 := by
      rw [other _ (show r≠i by intro e;exact b (e ▸ p)),v _ (List.mem_cons_of_mem _ p)]
    obtain ⟨y,e,l,q⟩ := ih _ j k z
    refine ⟨y,e,?_,?_⟩
    · intro r p
      rcases List.mem_cons.mp p with u|u
      · subst r
        rw [q i b,self,v i List.mem_cons_self,zero_add]
        exact Finset.mem_range.mp h
      exact l r u
    · intro r p
      rw [List.mem_cons,not_or] at p
      rw [q _ p.2,other _ p.1]

theorem multicolor [Fintype ι] {N : ℕ} {l : Label ι} (h : Faces N l) :
    ∃ x : Grid ι, (∀ j, x j<N) ∧ ∀ i, ∃ y : Grid ι, l i y≠l i x ∧
      ∀ j, y j=x j ∨ y j=x j+1 := by
  let S : List ι := Finset.univ.toList
  have d : S.Nodup := Finset.nodup_toList _
  have w (i : ι) : i∈S := Finset.mem_toList.mpr (Finset.mem_univ _)
  have z : ∀ i∈S, (0 : Grid ι) i=0 := fun _ _ => rfl
  obtain ⟨x,c,b,_⟩ := pick N S (degree l S S) 0 z d ((degree_one h S d z).trans_ne one_ne_zero)
  refine ⟨x,fun j => b j (w j),fun i => ?_⟩
  by_contra! a
  apply c
  apply flat l d x S (w i)
  intro y p
  by_contra k
  obtain ⟨j,m,n⟩ := a y k
  exact n ((p j).resolve_left m).2

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.multicolor
