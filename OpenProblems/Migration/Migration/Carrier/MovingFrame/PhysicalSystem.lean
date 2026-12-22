import Migration.Carrier.MovingFrame.MatrixTimeDeriv

/-! # Three matrix fields define the physical spatial operator -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}
  {V : Times S} {M : Mat} {q : ℕ} {L : DataSum E →L[ℂ] DataSum E}

structure System where
  A : Mat
  B : Mat
  C : Mat

namespace System

def coeff (P : System) (a b : ℝ) (i j : Slot) :=
  block a b 2 P.A i j + block a b 1 P.B i j + block a b 0 P.C i j

def action (P : System) (t x : ℝ) (v w z : Vec) :=
  act P.A t x z + act P.B t x w + act P.C t x v

def diagonal (D : Law a b d) : System := ⟨D.leading,D.B,D.C⟩

theorem coeff_diag (D : Law a b d) (i j : Slot) :
    (diagonal D).coeff a b i j = D.matrix i j := by
  simp [diagonal,coeff,block,Law.matrix]

def Represents (P : System) (V : Times S) (L : DataSum E →L[ℂ] DataSum E) :=
  ∃ X Y Z, Term 0 2 2 P.A V X ∧ Term 0 2 1 P.B V Y ∧ Term 0 2 0 P.C V Z ∧ L=X+Y+Z

theorem operator_exists [CompleteSpace E] (P : System) (V : Times S) :
    ∃ L, P.Represents V L := by
  obtain ⟨X,u⟩ := term_exists V P.A (show 0+2 ≤ 2 by decide)
  obtain ⟨Y,v⟩ := term_exists V P.B (show 0+1 ≤ 2 by decide)
  obtain ⟨Z,w⟩ := term_exists V P.C (show 0+0 ≤ 2 by decide)
  exact ⟨_,X,Y,Z,u,v,w,rfl⟩

end System

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.System.coeff_diag
#print axioms MigrationGeometry.Carrier.MovingFrame.System.operator_exists
