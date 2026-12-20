import SolitonClassification.Ray.CellVertices

/-! # A nonzero cell must have a sign change in every selected component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type} [DecidableEq ι]

abbrev Label (ι : Type) := ι → Grid ι → Bit

def mark (l : Label ι) (i : ι) (f : Form ι) : Form ι := fun S x => l i x*f S x

def degree (l : Label ι) : List ι → Form ι
  | [] => fun _ _ => 1
  | i::L => bd 1 (mark l i (degree l L))

theorem bd_one (S : List ι) : bd 1 (ι := ι) 1 S=0 := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    rw [bd_cons,show face i 1=1 from rfl,ih,add_zero]
    funext x
    exact CharTwo.add_self_eq_zero (1:Bit)

theorem closed_degree (l : Label ι) (L S : List ι) : bd 1 (degree l L) S=0 := by
  cases L with
  | nil => exact bd_one S
  | cons i L => exact bd_bd _ _ _

theorem bd_zero (S : List ι) : bd 1 (ι := ι) 0 S=0 := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    rw [bd_cons,show face i 0=0 from rfl,ih,add_zero]
    funext x
    exact CharTwo.add_self_eq_zero (0:Bit)

theorem flat (l : Label ι) {S : List ι} (a : S.Nodup) (x : Grid ι)
    (L : List ι) {j : ι} (b : j∈L) (v : ∀ y, vertex S x y → l j y=l j x) :
    degree l L S x=0 := by
  induction L generalizing j S x with
  | nil => simp at b
  | cons i L ih =>
    rw [degree]
    rcases List.mem_cons.mp b with rfl|h
    · have p : l j x=0 ∨ l j x=1 := by
        have m : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
        exact m _
      rcases p with e|e
      · rw [bd_congr _ 0 S x a ?_,bd_zero];rfl
        intro T _ _ y u
        rw [mark,v y (u y (vertex.self _ _)),e,zero_mul];rfl
      · rw [bd_congr _ (degree l L) S x a ?_,closed_degree];rfl
        intro T _ _ y u
        rw [mark,v y (u y (vertex.self _ _)),e,one_mul]
    · rw [bd_congr _ (degree l L) S x a ?_,closed_degree];rfl
      intro T d _ y u
      have r := ih d y h (fun z p => (v z (u z p)).trans (v y (u y (vertex.self _ _))).symm)
      rw [mark,r,mul_zero]

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.flat
