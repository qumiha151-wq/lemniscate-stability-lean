import Migration.Carrier.PhaseLinear.ExactTranslation

/-! # The prescribed translation is arbitrary and its two time realizations agree -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

structure Source (D : Tangent) (A B : ℝ) where
  cont : ContinuousData A B →L[ℂ] ContinuousData A B
  mass : IntegralData A B →L[ℂ] IntegralData A B
  cont_term : Term 0 0 0 D.multiply.mat (supTimes A B) cont
  mass_term : Term 0 0 0 D.multiply.mat (massTimes A B) mass

theorem source_exists (D : Tangent) (A B : ℝ) : Nonempty (Source D A B) := by
  obtain ⟨X,r⟩ := term_exists (supTimes A B) D.multiply.mat (show 0+0 ≤ 0 by decide)
  obtain ⟨Y,s⟩ := term_exists (massTimes A B) D.multiply.mat (show 0+0 ≤ 0 by decide)
  exact ⟨X,Y,r,s⟩

namespace Source
variable {D : Tangent} (L : Source D A B)

theorem agrees (f : ContinuousData A B) :
    L.mass (lift (incl A B) f) = lift (incl A B) (L.cont f) :=
  L.cont_term.inclusion L.mass_term (lift_spec _) f

theorem realizes (G : Solver D.system A B) (l : A ≤ B) (f : ContinuousData A B)
    (ht : t ∈ Icc A B) (a x : ℝ) :
    normalSymbol D t a x (vector l 0 0 (L.cont f + G.Ac (G.sup (L.cont f))) t a)
      (vector l 2 0 (G.sup (L.cont f)) t a) (vector l 2 1 (G.sup (L.cont f)) t a)
        (vector l 2 2 (G.sup (L.cont f)) t a) = along x (vector l 0 0 f t a) :=
  translation_solution D l G _ t ht a x _ (L.cont_term.physical l f le_rfl ht a)

end Source

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.source_exists
#print axioms MigrationGeometry.Carrier.PhaseLinear.Source.agrees
#print axioms MigrationGeometry.Carrier.PhaseLinear.Source.realizes
