import Migration.Carrier.SliceStress

/-! # A periodic correction anchored at an arbitrary reference cell -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

def modified (P s b a z x y : ℝ) :=
  b*z^2/2 + A.sx s * (b*cos a - P/(2*π)) + A.sy s * (b*sin a) -
    (A.σ s * A.p s * a + A.k s * (b*z)) +
    A.σ s * A.force s * (-sin (A.θ s) * (x-P/(2*π)*s) + cos (A.θ s) * y)

def corrected (P : ℝ) (B : Slice) (X Y : ℝ → ℝ) (s : ℝ) :=
  A.modified P s (B.σ s) (B.θ s) (B.k s) (X s) (Y s)

def flux (P : ℝ) (B : Slice) (X Y : ℝ → ℝ) (s : ℝ) :=
  A.sx s * (X s-P/(2*π)*s) + A.sy s * Y s - A.k s * B.θ s

variable {P : ℝ} {B : Slice} {X Y : ℝ → ℝ}

theorem flux_shift (j : B.Track P X Y) : Function.Periodic (A.flux P B X Y) (2*π) := by
  intro s
  have d := period_pos
  simp only [flux,A.sx_period s,A.sy_period s,A.pk s,B.pt s,j.shift s,j.per s]
  field_simp
  ring

theorem flux_d (j : B.Track P X Y) (s : ℝ) :
    HasDerivAt (A.flux P B X Y) (A.corrected P B X Y s - B.σ s * B.k s^2/2) s := by
  apply ((((A.sx_d s).mul ((j.dx s).sub ((hasDerivAt_id' s).const_mul (P/(2*π))))).add
    ((A.sy_d s).mul (j.dy s))).sub ((A.dk s).mul (B.dt s))).congr_deriv
  simp only [corrected,modified,Pi.sub_apply]
  ring

theorem corrected_energy (j : B.Track P X Y) (c : Continuous (A.corrected P B X Y)) :
    (∫ s in (0:ℝ)..2*π, A.corrected P B X Y s) = B.energy := by
  have d : Continuous (fun s => B.σ s * B.k s^2/2) :=
    (B.cs.mul (B.ck.pow 2)).div_const _
  have u := prim_eq (A.flux_d j) (c.sub d) (2*π)
  have v := A.flux_shift j 0
  rw [zero_add] at v
  rw [v,sub_self] at u
  unfold prim at u
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (d.intervalIntegrable _ _),
    intervalIntegral.integral_div,sub_eq_zero] at u
  exact u

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.flux_d
#print axioms MigrationGeometry.Carrier.Slice.corrected_energy
