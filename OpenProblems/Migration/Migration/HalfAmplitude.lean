import Migration.HalfSuffix
import Migration.HalfOrbit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s : ℝ}

def amplitude (P : ℕ → Panel) (k : ℕ → ℝ) (i j : ℕ) (a : ℝ) : ℝ :=
  Real.sqrt ((P j).loadMass a / period) * Real.exp (expense P k i j)

theorem amplitude_nonneg : 0 ≤ amplitude P k i j a := by unfold amplitude; positivity

theorem Plan.energy_paid (p : Plan P k) (d : Wide P k u) (data : UniformData P k u)
    (hi : i ≤ j) (hj : j ≤ 453) (hs : s ∈ Icc 0 (P i).S)
    (ha : a ∈ Ioo 0 (P j).S) (strict : AllSlices P (Guarded P (Interior P k u)) j a) :
    MassCap (P j) a ((P i).t s) (deriv (P j).t a) (2/5 * amplitude P k i j a) := by
  intro t ht
  apply (p.mass_to d data hi hj hs ha strict ht).trans
  have pp := period_pos
  have aux (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
    rcases le_total 0 x with h|h
    · exact (Real.sq_sqrt h).ge
    · exact h.trans (sq_nonneg _)
  have h := aux ((P j).loadMass a / period)
  have w := (div_le_iff₀ pp).mp h
  unfold amplitude
  have ex : Real.exp (expense P k i j)^2 = Real.exp (2*expense P k i j) := by
    rw [sq,← Real.exp_add,two_mul]
  rw [mul_pow,mul_pow,ex]
  linarith only [mul_le_mul_of_nonneg_right w (Real.exp_pos (2*expense P k i j)).le,
    mul_nonneg (mul_nonneg pp.le (sq_nonneg (Real.sqrt ((P j).loadMass a / period))))
      (Real.exp_pos (2*expense P k i j)).le]

theorem AllSlices.weak (guard : AllSlices P (Guarded P (Interior P k u)) j a) :
    AllSlices P (Enclosure P k u) j a :=
  fun i hi s hs w => band_relax _ (guard i hi s hs w).1

theorem Plan.response_point (p : Plan P k) (d : Wide P k u) (data : UniformData P k u)
    (hi : i ≤ j) (hj : j ≤ 453) (hs : s ∈ Icc 0 (P i).S)
    (ha : a ∈ Ioo 0 (P j).S) (strict : AllSlices P (Guarded P (Interior P k u)) j a)
    (age : (P i).t s < (P j).t a) (x : ℝ) :
    let t := (P j).t a - (P i).t s
    let Z := response (P j).run.B (deriv (P j).t a) a t
    let h := eighth (effective (k i) t)
    let D := amplitude P k i j a
    |Z x| * h ≤ 2*(2/5*D) ∧ |iteratedDeriv 2 Z x| * h^5 ≤ 2*(2/5*D) := by
  obtain ⟨H,b,θ,h⟩ := native_history age.le
  have en := p.energy_paid d data hi hj hs ha strict
  exact h.response_bound p d hi hj hs (Ioo_subset_Icc_self ha) strict.extract.2 strict.weak age
    (mul_nonneg (by norm_num) amplitude_nonneg) en x

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.amplitude_nonneg
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.energy_paid
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.AllSlices.weak
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.response_point
