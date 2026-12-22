import Migration.Carrier.MovingFrame.FrameEstimates

/-! # Checking the principal symbol on two columns suffices -/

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

variable {P : System} {F : Frame a b d}
  {U Z X Y : ContinuousData a b →L[ℂ] ContinuousData a b}
  {H : IntegralData a b →L[ℂ] ContinuousData a b}
  {T B W : IntegralData a b →L[ℂ] IntegralData a b}

theorem Frame.leading_columns (F : Frame a b d) (P : System) (t x : ℝ) (v : Vec) (i : Bool) :
    act (F.law P).leading t x v i =
      (Macro.sign i : ℂ) * F.c (t,x) * v i := by
  cases i <;> simp [act,Law.leading_at,Frame.law]

theorem Frame.of_columns (r : ∀ t ∈ Icc a b, ∀ x v, act F.R t x (act F.S t x v) = v)
    (e : ∀ t ∈ Icc a b, ∀ x i j,
      (P.A i false).atTime t x * (F.R false j).atTime t x +
        (P.A i true).atTime t x * (F.R true j).atTime t x =
      (F.R i j).atTime t x * ((Macro.sign j : ℂ) * F.c (t,x))) :
    F.Diagonalizes P := by
  refine ⟨r,fun t ht x v => ?_⟩
  funext i
  unfold act
  have h (j : Bool) := F.leading_columns P t x v j
  unfold act at h
  rw [h,h]
  linear_combination v false * e t ht x i false + v true * e t ht x i true

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.of_columns
