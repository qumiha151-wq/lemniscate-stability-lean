import Migration.Carrier.Macro.TrialAgreement

/-! # A quadratic residual correction on both time spaces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ} {D : Law a b d}
  {L K P : ContinuousData a b →L[ℂ] ContinuousData a b}
  {l : a ≤ b}

variable {A B M H : IntegralData a b →L[ℂ] IntegralData a b}
  {U Y : IntegralData a b →L[ℂ] ContinuousData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}
  {Z : ContinuousData a b →L[ℂ] ContinuousData a b}

variable {Q : ContinuousData a b →L[ℂ] ContinuousData a b}
  {G : IntegralData a b →L[ℂ] ContinuousData a b}

theorem cancel_twice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E →L[ℂ] E) (x : E) : x+M x - M (x+M x) + M (M x) = x := by
  rw [map_add]
  abel

theorem corrected_sup (r : ∀ x, SolvesC L (P x) (x-K x)) (h : ∀ x, SolvesC L (Q x) x)
    (x : ContinuousData a b) :
    SolvesC L (twice P K Q (K.comp K) x) x := by
  have z := (continuous_linear L).add (r (x+K x)) (h (K (K x)))
  rw [cancel_twice] at z
  exact z

theorem corrected_mass
    (r : ∀ x, SolvesI A (U x) (B x) (x-M x))
    (h : ∀ x, SolvesI A (Z (Q x)) (J (Q x)) (J x)) (g : ∀ x, J (G x) = M (M x))
    (x : IntegralData a b) :
    SolvesI A (twice U M (Z.comp Q) G x) (twice B M (J.comp Q) G x) x := by
  have z := (r (x+M x)).add (h (G x))
  rw [g,cancel_twice] at z
  exact z

theorem corrected_agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : IntegralData a b →L[ℂ] E} {V : ContinuousData a b →L[ℂ] E}
    (p : ∀ y, X (J y) = V (P y))
    (m : ∀ y, M (J y) = J (K y)) (g : ∀ y, G (J y) = K (K y)) (Q)
    (y : ContinuousData a b) :
    twice X M (V.comp Q) G (J y) = V (twice P K Q (K.comp K) y) := by
  rw [twice_apply,twice_apply,m,← map_add,p,g,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,map_add V]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.corrected_mass
#print axioms MigrationGeometry.Carrier.Macro.corrected_sup
#print axioms MigrationGeometry.Carrier.Macro.corrected_agree
