import Migration.LaurentTimeChange
import Migration.LaurentNormalPrimitive

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

/-- A continuous common budget, independent of the chosen moving frame. -/
def source (p : Series) (t : ℝ) := Real.sqrt (timeEnergy p t)
theorem source_cont (p : Series) : Continuous (source p) := (timeEnergy_cont p).sqrt
theorem source_nonneg (p : Series) (t : ℝ) : 0 ≤ source p t := Real.sqrt_nonneg _
theorem source_sq (p : Series) (t : ℝ) : source p t ^ 2 = timeEnergy p t :=
  Real.sq_sqrt (energy_nonneg _)

/-- The integrated source for any positive test radius. -/
theorem source_average {p : Series} {b : ℝ} (hb : 0 < b)
    (small : Real.pi * squareMass p ≤ b^2) :
    (∫ t in (-1:ℝ)..1, source p t) / 2 ≤ b := by
  have cs := source_cont p
  have ce := timeEnergy_cont p
  have a := intervalIntegral.integral_mono_on (f:=fun t => 2*b*source p t)
    (g:=fun t => timeEnergy p t+b^2) (μ:=volume) (by norm_num : (-1:ℝ) ≤ 1)
    ((continuous_const.mul cs : Continuous (fun t => (2*b)*source p t)).intervalIntegrable ..)
    ((ce.add continuous_const : Continuous (fun t => timeEnergy p t+b^2)).intervalIntegrable ..)
    (fun t _ => by
      nlinarith only [source_sq p t, sq_nonneg (source p t-b)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ce.intervalIntegrable (-1) 1)
      (continuous_const.intervalIntegrable (-1) 1),intervalIntegral.integral_const,
    smul_eq_mul] at a
  apply le_of_mul_le_mul_left _ hb
  linarith only [a,(uniform_time_energy p).trans small]

theorem merged_source (p : Series) (t : ℝ) (T : ℝ → ℂ)
    (ct : Continuous T) (unit : ∀ x, ‖T x‖=1) :
    let f := fun x => T x * value p (Real.arccos t) x
    MeanPrimitive f (centeredIntegral f) ∧
    ‖coeff f 0‖^2 + circleEnergy (centeredIntegral f) ≤ source p t ^ 2 := by
  have c := ct.mul (value_cont p (Real.arccos t))
  exact ⟨centered_spec c, ((centered_spec c).energy c).trans_eq
    ((phase_energy _ T unit).trans (source_sq p t).symm)⟩

/-- A single quadratic test replaces the time quadrature and the spatial
band partition for all residual polynomials of temporal degree at most 80. -/
theorem one_budget {p : Series} {b : ℝ} (hb : 0 < b)
    (deg : ∀ k ∈ p.support, |k.1| ≤ 80) (small : squareMass p ≤ b^2/4) :
    Continuous (source p) ∧ (∫ t in (-1:ℝ)..1, source p t) / 2 ≤ b ∧
    (∀ t, 0 ≤ source p t ∧ source p t ≤ (13/2)*b) ∧
    ∀ (t : ℝ) (T : ℝ → ℂ), Continuous T → (∀ x, ‖T x‖=1) →
      let f := fun x => T x * value p (Real.arccos t) x
      MeanPrimitive f (centeredIntegral f) ∧
      ‖coeff f 0‖^2 + circleEnergy (centeredIntegral f) ≤ source p t ^ 2 := by
  refine ⟨source_cont p,source_average hb ?_,?_,merged_source p⟩
  · have a := mul_le_mul_of_nonneg_left small Real.pi_pos.le
    exact a.trans (by nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg b)])
  · intro t
    refine ⟨source_nonneg p t,le_of_sq_le_sq ?_ (by positivity)⟩
    rw [source_sq,timeEnergy]
    have r := slice_energy (J:=80) deg (Real.arccos t)
    norm_num at r
    nlinarith only [r, small, sq_nonneg b]

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.one_budget
