import SolitonClassification.Ray.OuterFaces

/-! # Odd total degree from opposite boundary colors -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type} [DecidableEq ι]

variable {N : ℕ} {l : Label ι} (h : Faces N l)
include h

theorem side_sum (i : ι) (L : List ι) {j : ι} (p : j∈L)
    {S : List ι} (d : S.Nodup) (r : j∉S) {x : Grid ι} (v : x j=0 ∨ x j=N) :
    total N (mark l i (degree l L)) S x=0 := by
  rw [total,←box_zero N S x]
  apply box_congr
  intro y w
  rw [mark,side h d L p r (by rw [w j r];exact v),mul_zero]
  rfl

theorem walls {i : ι} {S : List ι} (b : i∉S) (d : S.Nodup)
    {x : Grid ι} (v : ∀ j∈S, x j=0) :
    bd N (face i (total N (mark l i (degree l S)))) S x=0 := by
  apply bd_vanish d
  intro j p T c t q
  have u := List.nodup_cons.mpr (show i∉T ∧ T.Nodup from ⟨fun k => b (t k),c⟩)
  have w : j∉i::T := by
    rw [List.mem_cons,not_or]
    exact ⟨fun e => b (e ▸ p),q⟩
  exact ⟨side_sum h i S p u w (.inr (by rw [self,v _ p,zero_add])),
    side_sum h i S p u w (.inl (v j p))⟩

theorem degree_one (S : List ι) (d : S.Nodup) {x : Grid ι} (v : ∀ j∈S, x j=0) :
    box N S (degree l S S) x=1 := by
  induction S generalizing x with
  | nil => rfl
  | cons i S ih =>
    obtain ⟨b,k⟩ := List.nodup_cons.mp d
    have w := v i List.mem_cons_self
    have z (j) (p : j∈S) := v j (List.mem_cons_of_mem _ p)
    let f := mark l i (degree l S)
    have lo : total N f S x=0 := by
      rw [total,←box_zero N S x]
      apply box_congr
      intro y e
      rw [show f S y=l i y*degree l S S y from rfl,(h i y).1 ((e i b).trans w),zero_mul]
      rfl
    have hi : total N f S (move x i N)=1 := by
      have j (m) (p : m∈S) : move x i N m=0 := by
        rw [other _ (show m≠i by intro e;exact b (e ▸ p)),z m p]
      refine (box_congr N S (f := f S) (g := degree l S S) ?_).trans (ih k j)
      intro y e
      rw [show f S y=l i y*degree l S S y from rfl,(h i y).2 (by rw [e i b,self,w,zero_add]),one_mul]
    rw [degree,stokes,bd_cons,Pi.add_apply,walls h b k z,diff,hi,lo,add_zero,add_zero]

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.degree_one
