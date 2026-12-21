import Migration.Carrier.NormalMatrix

/-! # All differentiated amplitudes of the moving frame contain the same first power of the step -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

def amplitude (Y : ℝ → ℝ → ℂ) (e τ x : ℝ) := da Y (slowTime e τ) (e*x)

def shifts (Y : ℝ → ℝ → ℂ) (q : CellPoint) : Fields :=
  let s : ℂ := q.1
  let u := q.2.2.1
  let a := q.2.2.2
  let B := da (da (da Y))
  (da (da Y) u a,s*B u a,s^2 * da B u a,s^3 * da (da B) u a,
    (clockFactor:ℂ)*s*dt (da Y) u a)

theorem amplitude_smooth (d : RegularOn Y J) (h : slowTime e τ ∈ J) :
    ContDiff ℝ ∞ (amplitude Y e τ) :=
  (smooth_slice (fun a => da_smooth (d.smooth _ h a))).comp (contDiff_const.mul contDiff_id)

theorem amplitude_time (d : RegularOn Y J) (h : slowTime e τ ∈ J) (x : ℝ) :
    HasDerivAt (fun s => amplitude Y e s x)
      ((e:ℂ)*(shifts Y (e,x,slowTime e τ,e*x)).2.2.2.2) τ := by
  apply (timing (ε := e) (τ := τ) (time_slice (da_smooth (d.smooth _ h (e*x))))).congr_deriv
  simp only [shifts,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem stretch_three {Z : ℝ → ℂ} (d : ContDiff ℝ ∞ Z) (e : ℝ) :
    Horizontal.drive (stretch Z e) =
      fun x => (e:ℂ)^3 * Horizontal.drive Z (e*x) := by
  unfold Horizontal.drive
  rw [funext (stretch_two d e)]
  funext x
  refine (((slow (smooth_deriv (smooth_deriv d)) e x).const_mul (e:ℂ)).const_mul
    (e:ℂ)).deriv.trans ?_
  ring

theorem stretch_four {Z : ℝ → ℂ} (d : ContDiff ℝ ∞ Z) (e x : ℝ) :
    deriv (Horizontal.drive (stretch Z e)) x =
      (e:ℂ)^4 * deriv (Horizontal.drive Z) (e*x) := by
  rw [stretch_three d e]
  refine ((slow (Horizontal.drive_smooth d) e x).const_mul ((e:ℂ)^3)).deriv.trans ?_
  ring

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.amplitude_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.amplitude_time
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.stretch_three
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.stretch_four
