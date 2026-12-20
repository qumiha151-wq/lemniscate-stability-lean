import SolitonClassification.Ray.GridBoundary

/-! # Vertices of an elementary cell and the locality of its boundary -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type} [DecidableEq ι]

def vertex (S : List ι) (x y : Grid ι) :=
  ∀ j, y j=x j ∨ (j∈S ∧ y j=x j+1)

omit [DecidableEq ι] in
theorem vertex.self (S : List ι) (x : Grid ι) : vertex S x x := fun _ => Or.inl rfl

omit [DecidableEq ι] in
theorem vertex.raise {S : List ι} {x y : Grid ι} (a : vertex S x y) (i : ι) :
    vertex (i::S) x y := by
  intro j
  exact (a j).imp_right fun b => ⟨List.mem_cons_of_mem _ b.1,b.2⟩

theorem vertex.shift {S : List ι} {x y : Grid ι} {i : ι} (b : i∉S)
    (a : vertex S (move x i 1) y) : vertex (i::S) x y := by
  intro j
  by_cases v : j=i
  · subst j
    exact .inr ⟨List.mem_cons_self,Eq.trans
      ((a i).resolve_right fun w => b w.1) (Cube.self _ _ _)⟩
  · have k := a.raise i j
    rwa [other _ v] at k

theorem bd_congr (f g : Form ι) (S : List ι) (x : Grid ι) (u : S.Nodup)
    (h : ∀ T : List ι, T.Nodup → T ⊆ S → ∀ y, (∀ z, vertex T y z → vertex S x z) → f T y=g T y) :
    bd 1 f S x=bd 1 g S x := by
  induction S generalizing f g x with
  | nil => rfl
  | cons i S ih =>
    obtain ⟨b,v⟩ := List.nodup_cons.mp u
    have z := h S v (List.subset_cons_of_subset i (List.Subset.refl S))
    simp only [bd_cons,Pi.add_apply,diff]
    rw [z _ (fun _ p => p.shift b),z _ (fun _ p => p.raise i)]
    apply congrArg (g S (move x i 1)+g S x+·)
    apply ih _ _ _ v
    intro T d l y j
    apply h _ (List.nodup_cons.mpr ⟨fun p => b (l p),d⟩) (List.cons_subset_cons i l) y
    intro z p m
    have e : y i=x i := (j y (vertex.self _ _) i).resolve_right fun q => b q.1
    by_cases a : m=i
    · subst m
      rw [←e]
      exact (p i).imp_right fun q => ⟨List.mem_cons_self,q.2⟩
    have k : vertex T y (Function.update z i (y i)) := by
      intro r
      by_cases w : r=i
      · subst r;exact .inl (Function.update_self ..)
      · rw [Function.update_of_ne w]
        exact (p r).imp_right fun q => ⟨(List.mem_cons.mp q.1).resolve_left w,q.2⟩
    have u := (j _ k).raise i m
    rwa [Function.update_of_ne a] at u

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.bd_congr
