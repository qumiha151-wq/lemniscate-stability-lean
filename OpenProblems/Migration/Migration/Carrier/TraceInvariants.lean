import Migration.Carrier.GraphTrack

/-! # Energy and lift width are determined by the parameterized curve -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

namespace Track

variable {A} {B : Slice} {P Q : ℝ} (a : A.Track P f g) (b : B.Track Q f g)
include a b

theorem speeds (s : ℝ) : A.σ s = B.σ s := by
  have x := congrArg (fun z : ℝ => z^2) ((a.dx s).unique (b.dx s))
  have y := congrArg (fun z : ℝ => z^2) ((a.dy s).unique (b.dy s))
  have d : A.σ s^2 = B.σ s^2 := by
    linear_combination x + y - A.σ s^2 * sin_sq_add_cos_sq (A.θ s) +
      B.σ s^2 * sin_sq_add_cos_sq (B.θ s)
  nlinarith [A.reg s,B.reg s]

theorem directions (s : ℝ) : cos (A.θ s) = cos (B.θ s) ∧ sin (A.θ s) = sin (B.θ s) := by
  have x := (a.dx s).unique (b.dx s)
  have y := (a.dy s).unique (b.dy s)
  rw [a.speeds b s] at x y
  exact ⟨mul_left_cancel₀ (B.reg s).ne' x,mul_left_cancel₀ (B.reg s).ne' y⟩

theorem turns (s : ℝ) : A.σ s * A.k s = B.σ s * B.k s := by
  have x := (A.dt s).cos
  have y := (A.dt s).sin
  rw [funext (fun s => (a.directions b s).1),(a.directions b s).2] at x
  rw [funext (fun s => (a.directions b s).2),(a.directions b s).1] at y
  have u := x.unique (B.dt s).cos
  have v := y.unique (B.dt s).sin
  linear_combination -sin (B.θ s) * u + cos (B.θ s) * v -
    (A.σ s*A.k s - B.σ s*B.k s) * sin_sq_add_cos_sq (B.θ s)

theorem curvature (s : ℝ) : A.k s = B.k s := by
  have u := a.turns b s
  rw [a.speeds b] at u
  exact mul_left_cancel₀ (B.reg s).ne' u

theorem invariants : A.span = B.span ∧ A.energy = B.energy := by
  have e (s : ℝ) : HasDerivAt (fun s => A.θ s-B.θ s) 0 s :=
    ((A.dt s).sub (B.dt s)).congr_deriv (sub_eq_zero.mpr (a.turns b s))
  have d : (fun z : ℝ × ℝ => A.θ z.1-A.θ z.2) =
      fun z : ℝ × ℝ => B.θ z.1-B.θ z.2 := by
    funext z
    linarith [zero_d e z.1,zero_d e z.2]
  constructor
  · unfold span width
    rw [d]
  unfold energy total
  rw [funext (a.speeds b),funext (a.curvature b)]

end Track
end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.Track.invariants
