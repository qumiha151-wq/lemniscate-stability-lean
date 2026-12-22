import Migration.Carrier.PhaseLinear.PhaseAction

/-! # Free ends for the linearization along a regular periodic phase curve -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

open Modulation

theorem phase_inverse (l : a < b) (s : 0 < ε)
    (h : RegularOn Y (Icc (a-ε) (b+ε))) (v : Modulation.Cyclic Y) :
    ∃ (D : Tangent) (G : Solver D.system a b) (C : ℝ),
      D.Fits Y a b ∧ 0 ≤ C ∧ G.Bounds C ∧
      (∀ f, D.system.Classical l.le (G.sup f) f) ∧
      ∀ t ∈ Icc a b, ∀ x u p q r,
        pair r - D.system.action t x (pair u) (pair p) (pair q) =
          pair (linearPhase (da Y t x) (da (da Y) t x) p q r) := by
  obtain ⟨D,w⟩ := regular_tangent s l.le h v
  obtain ⟨G,C,k,n⟩ := D.inverse l
  exact ⟨D,G,C,w,k,n,G.classical l.le,fun _ ht => w.linearized ht⟩

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.phase_inverse
