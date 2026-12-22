import Migration.Carrier.Macro.DefectCorrection

/-! # One bounded linear selection on both time spaces -/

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

structure Inverse (D : Law a b d) where
  Ac : ContinuousData a b →L[ℂ] ContinuousData a b
  Am : IntegralData a b →L[ℂ] IntegralData a b
  sup : ContinuousData a b →L[ℂ] ContinuousData a b
  mass : IntegralData a b →L[ℂ] IntegralData a b
  trace : IntegralData a b →L[ℂ] ContinuousData a b
  inc : ContinuousData a b →L[ℂ] IntegralData a b
  drop : ContinuousData a b →L[ℂ] ContinuousData a b
  sup_map : SpatialMap D (supTimes a b) Ac
  mass_map : SpatialMap D (massTimes a b) Am
  inc_map : Lifts 0 (incl a b) inc
  drop_map : Lifts 2 (ContinuousLinearMap.id ℂ (Paths a b)) drop
  continuous : ∀ f, SolvesC Ac (sup f) f
  integral : ∀ f, SolvesI Am (trace f) (mass f) f
  match_trace : ∀ f, trace (inc f) = drop (sup f)
  match_mass : ∀ f, mass (inc f) = inc (sup f)

theorem select_common (u : SpatialMap D (supTimes a b) L) (v : SpatialMap D (massTimes a b) A)
    (j : Lifts 0 (incl a b) J) (z : Lifts 2 (ContinuousLinearMap.id ℂ (Paths a b)) Z)
    (r : ∀ x, SolvesC L (P x) (x-K x)) (h : ∀ x, SolvesC L (Q x) x)
    (s : ∀ x, SolvesI A (U x) (B x) (x-M x))
    (p : ∀ x, U (J x) = Z (P x)) (q : ∀ x, B (J x) = J (P x))
    (m : ∀ x, M (J x) = J (K x)) (f : ∀ x, J (G x) = M (M x))
    (g : ∀ x, G (J x) = K (K x)) :
    Nonempty (Inverse D) :=
  ⟨⟨L,A,twice P K Q (K.comp K),twice B M (J.comp Q) G,twice U M (Z.comp Q) G,J,Z,
    u,v,j,z,corrected_sup r h,corrected_mass s (fun x => (h x).integral u v j z) f,
    corrected_agree p m g Q,corrected_agree q m g Q⟩⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.select_common
