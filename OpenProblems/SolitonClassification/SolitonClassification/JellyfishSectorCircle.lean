import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Set Function
namespace ClosedSimilarity.JellyfishSector

/-- Half-open arc labels cover the actual parameter circle exactly at all
seams, including its closing seam at zero. -/
private theorem cover {n : ℕ} [Fact (0 < (n:ℝ))] (p : AddCircle (n:ℝ)) :
    ∃ (i : Fin n) (t : ℝ), t ∈ Ico (0:ℝ) 1 ∧
      p = (↑((i.val:ℝ)+t) : AddCircle (n:ℝ)) := by
  let q := AddCircle.equivIco (n:ℝ) (0:ℝ) p
  have qn : (q.val:ℝ) < (n:ℝ) := by simpa using q.property.2
  have lower := Nat.floor_le q.property.1
  have upper := Nat.lt_floor_add_one q.val
  let i : Fin n := ⟨⌊q.val⌋₊, by exact_mod_cast lower.trans_lt qn⟩
  refine ⟨i,q.val-(i.val:ℝ),⟨sub_nonneg.mpr lower,?_⟩,?_⟩
  · change q.val - (⌊q.val⌋₊:ℝ) < 1
    linarith
  · rw [add_sub_cancel]
    exact (AddCircle.coe_equivIco (p:=(n:ℝ)) (a:=0) (y:=p)).symm

/-- A cycle of injective arcs in disjoint open sectors is injective on the
whole parameter circle when its left endpoints are distinct and meet no
open arc. The right endpoints are already the next arc's left endpoints
because the map is defined on the parameter circle. -/
theorem cyclic_sector_injective {n : ℕ} (np : 0 < n) {X : Type*}
    (g : AddCircle (n:ℝ) → X) (U : Fin n → Set X)
    (separate : Pairwise (fun i j => Disjoint (U i) (U j)))
    (open_arc : ∀(i : Fin n) (t : ℝ), t ∈ Ioo (0:ℝ) 1 →
       g (↑((i.val:ℝ)+t) : AddCircle (n:ℝ)) ∈ U i)
    (seams : Injective (fun i : Fin n => g ((i.val:ℝ) : AddCircle (n:ℝ))))
    (seams_out : ∀i j : Fin n, g ((i.val:ℝ) : AddCircle (n:ℝ)) ∉ U j)
    (arc_inj : ∀i : Fin n, InjOn (fun t : ℝ => g (↑((i.val:ℝ)+t) : AddCircle (n:ℝ)))
      (Icc (0:ℝ) 1)) : Injective g := by
  let : Fact (0 < (n:ℝ)) := ⟨by exact_mod_cast np⟩
  intro x y eq
  obtain ⟨i,s,hs,rfl⟩ := cover x
  obtain ⟨j,t,ht,rfl⟩ := cover y
  by_cases zs : s=0
  · subst s
    simp only [add_zero] at eq ⊢
    by_cases zt : t=0
    · subst t
      simp only [add_zero] at eq ⊢
      rw [seams eq]
    · exact False.elim (seams_out i j (eq ▸ open_arc j t ⟨lt_of_le_of_ne ht.1 (Ne.symm zt),ht.2⟩))
  · have si := open_arc i s ⟨lt_of_le_of_ne hs.1 (Ne.symm zs),hs.2⟩
    by_cases zt : t=0
    · subst t
      simp only [add_zero] at eq ⊢
      exact False.elim (seams_out j i (eq ▸ si))
    · have tj := open_arc j t ⟨lt_of_le_of_ne ht.1 (Ne.symm zt),ht.2⟩
      have ij : i=j := by
        by_contra h
        exact Set.disjoint_left.mp (separate h) si (eq ▸ tj)
      subst j
      have st := arc_inj i ⟨hs.1,hs.2.le⟩ ⟨ht.1,ht.2.le⟩ eq
      rw [st]

/-- A continuous arrangement as above is a closed topological embedding.
This last implication uses compactness of the parameter circle. -/
theorem closed_embedding_of_circle_injective {n : ℕ} (np : 0<n) {X : Type*}
    [TopologicalSpace X] [T2Space X] {g : AddCircle (n:ℝ) → X} (cg : Continuous g)
    (inj : Injective g) : Topology.IsClosedEmbedding g := by
  let : Fact (0 < (n:ℝ)) := ⟨by exact_mod_cast np⟩
  exact cg.isClosedEmbedding inj

end ClosedSimilarity.JellyfishSector
#print axioms ClosedSimilarity.JellyfishSector.cyclic_sector_injective
#print axioms ClosedSimilarity.JellyfishSector.closed_embedding_of_circle_injective
