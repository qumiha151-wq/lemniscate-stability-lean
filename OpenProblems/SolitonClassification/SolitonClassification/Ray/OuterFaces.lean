import SolitonClassification.Ray.CellParity

/-! # Reduction to one exposed face and cancellation on a fixed coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type} [DecidableEq ι]

theorem bd_vanish {N : ℕ} {f : Form ι} {S : List ι} {x : Grid ι}
    (a : S.Nodup) (h : ∀ j∈S, ∀ T : List ι, T.Nodup → T ⊆ S → j∉T →
      f T (move x j N)=0 ∧ f T x=0) : bd N f S x=0 := by
  induction S generalizing f with
  | nil => rfl
  | cons i S ih =>
    obtain ⟨b,v⟩ := List.nodup_cons.mp a
    obtain ⟨m,n⟩ := h i List.mem_cons_self S v (List.subset_cons_of_subset _ (List.Subset.refl S)) b
    have z : bd N (face i f) S x=0 := by
      apply ih v
      intro j r T k l p
      exact h j (List.mem_cons_of_mem _ r) _ (List.nodup_cons.mpr ⟨fun q => b (l q),k⟩)
        (List.cons_subset_cons _ l) (by simp only [List.mem_cons,not_or];exact
          ⟨fun u => b (u ▸ r),p⟩)
    simp only [bd_cons,Pi.add_apply,diff,m,n,z,add_zero]

def Faces (N : ℕ) (l : Label ι) :=
  ∀ i x, (x i=0 → l i x=0) ∧ (x i=N → l i x=1)

omit [DecidableEq ι] in
theorem Faces.constant {N : ℕ} {l : Label ι} (h : Faces N l) {x y : Grid ι} {j : ι}
    (e : x j=0 ∨ x j=N) (p : y j=x j) : l j y=l j x := by
  rcases e with a|a
  · rw [(h _ _).1 (p.trans a),(h _ _).1 a]
  · rw [(h _ _).2 (p.trans a),(h _ _).2 a]

theorem side {N : ℕ} {l : Label ι} (h : Faces N l) {S : List ι} {x : Grid ι}
    (d : S.Nodup) (L : List ι) {j : ι} (p : j∈L) (r : j∉S) (v : x j=0 ∨ x j=N) :
    degree l L S x=0 := by
  apply flat l d x L p
  exact fun y w => h.constant v ((w j).resolve_right fun q => r q.1)

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.side
#print axioms ClosedSimilarity.Limits.Ray.Cube.bd_vanish
