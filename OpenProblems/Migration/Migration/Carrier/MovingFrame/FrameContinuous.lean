import Migration.Carrier.MovingFrame.ClassicalSystem

/-! # Free-end inversion in the moving frame for continuous inputs -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {M : Mat} {q : ℕ} {L : ContinuousData a b →L[ℂ] ContinuousData a b}
  {A : IntegralData a b →L[ℂ] IntegralData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}

namespace Frame
variable {F : Frame a b d} {P : System}
  {X Y K : ContinuousData a b →L[ℂ] ContinuousData a b}

theorem Diagonalizes.continuous_inverse (h : F.Diagonalizes P) (l : a < b) :
    ∃ (L Q : ContinuousData a b →L[ℂ] ContinuousData a b), P.Represents (supTimes a b) L ∧
      ∀ f, SolvesC L (Q f) f ∧ P.Classical l.le (Q f) f := by
  obtain ⟨L,u⟩ := P.operator_exists (supTimes a b)
  obtain ⟨X,r⟩ := term_exists (supTimes a b) F.R (show 2+0 ≤ 2 by decide)
  obtain ⟨Y,j⟩ := term_exists (supTimes a b) F.S (show 0+0 ≤ 0 by decide)
  obtain ⟨G⟩ := (F.law P).free_inverse l
  refine ⟨L,X.comp (G.sup.comp Y),u,fun f => ?_⟩
  have e := h.lift l.le u r j G f
  exact ⟨e,(u.classical_iff l.le _ _).mp e⟩

end Frame

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.Diagonalizes.continuous_inverse
