import Migration.Carrier.MovingFrame.FrameMotion

/-! # The continuous free-end problem is the original spatial equation -/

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

namespace System

variable {P : System} {D : Law a b d}

def Classical (P : System) (l : a ≤ b) (u f : ContinuousData a b) : Prop :=
  ∀ t ∈ Ioo a b, ∀ x i, HasDerivAt (fun s => vector l 2 0 u s x i)
    ((vector l 0 0 f t x + P.action t x (vector l 2 0 u t x)
      (vector l 2 1 u t x) (vector l 2 2 u t x)) i) t

theorem Represents.classical_iff (e : P.Represents (supTimes a b) L) (l : a ≤ b)
    (u f : ContinuousData a b) :
    SolvesC L u f ↔ P.Classical l u f := by
  change Motion 2 u (f + L u) ↔ _
  rw [motion_iff l]
  have z (t : ℝ) (h : t ∈ Ioo a b) (x : ℝ) :
      vector l 0 0 (f + L u) t x =
        vector l 0 0 f t x + P.action t x (vector l 2 0 u t x)
          (vector l 2 1 u t x) (vector l 2 2 u t x) := by
    rw [vector_add,e.physical l u (Ioo_subset_Icc_self h)]
  constructor
  · intro q t h x i
    rw [← z t h x]
    exact q i t h x
  intro q i t h x
  exact (q t h x i).congr_deriv (congrFun (z t h x).symm i)

end System

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.System.Represents.classical_iff
