import Migration.LabelFinal

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A finite Fourier factor with arbitrary signed frequencies. -/
def factor (s : Finset ℤ) (q : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ s, q k * direction ((k:ℝ)*x)

def factorSquare (s : Finset ℤ) (q : ℤ → ℂ) (x : ℝ) : ℝ := ‖factor s q x‖^2

theorem factor_zero (s : Finset ℤ) (q : ℤ → ℂ) :
    factor s q 0 = ∑ k ∈ s, q k := by simp [factor,direction]

theorem factor_periodic (s : Finset ℤ) (q : ℤ → ℂ) : Function.Periodic (factor s q) period := by
  intro x
  change ∑ k ∈ s, q k * Field.wave k (x + Field.period) = ∑ k ∈ s, q k * Field.wave k x
  simp only [← Field.fourier_wave,AddCircle.coe_add_period]

theorem factor_deriv (s : Finset ℤ) (q : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (factor s q) (factor s (fun k => (k:ℂ) * Complex.I * q k) x) x := by
  unfold factor
  apply HasDerivAt.fun_sum (A := fun k y => q k * direction ((k:ℝ)*y))
  intro k _
  apply ((Field.wave_hasDerivAt k x).const_mul (q k)).congr_deriv
  change _ = (k:ℂ) * Complex.I * q k * Field.wave k x
  ring

theorem factor_cont (s : Finset ℤ) (q : ℤ → ℂ) : Continuous (factor s q) :=
  continuous_iff_continuousAt.mpr fun x => (factor_deriv s q x).continuousAt

theorem factorSquare_periodic (s : Finset ℤ) (q : ℤ → ℂ) :
    Function.Periodic (factorSquare s q) period :=
  fun x => by rw [factorSquare,factorSquare,factor_periodic s q x]

theorem factorSquare_zero (s : Finset ℤ) (q : ℤ → ℂ) :
    factorSquare s q 0 = ‖∑ k ∈ s, q k‖^2 := by rw [factorSquare,factor_zero]

theorem factorSquare_nonneg (s : Finset ℤ) (q : ℤ → ℂ) (x : ℝ) :
    0 ≤ factorSquare s q x := sq_nonneg _

theorem factor_mul_star_sum (s t : Finset ℤ) (q r : ℤ → ℂ) (x : ℝ) :
    factor s q x * star (factor t r x) =
      ∑ k ∈ s, ∑ l ∈ t, q k * star (r l) * direction (((k:ℝ)-(l:ℝ))*x) := by
  simp only [factor,Complex.star_def,map_sum,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have turn : direction (((k:ℝ)-(l:ℝ))*x) =
      direction ((k:ℝ)*x) * conj (direction ((l:ℝ)*x)) := by
    unfold direction
    rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    congr 1
    push_cast
    ring
  rw [map_mul,turn]
  ring

theorem factorSquare_expansion (s : Finset ℤ) (q : ℤ → ℂ) (x : ℝ) :
    factorSquare s q x =
      ∑ k ∈ s, ∑ l ∈ s, (q k * star (q l) * direction (((k:ℝ)-(l:ℝ))*x)).re := by
  have e := congrArg Complex.re (factor_mul_star_sum s s q q x)
  simpa only [factorSquare,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,Complex.re_sum] using e

theorem factorSquare_deriv (s : Finset ℤ) (q : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (factorSquare s q)
      (∑ k ∈ s, ∑ l ∈ s, ((((k:ℝ)-(l:ℝ):ℝ):ℂ) * Complex.I * q k *
        star (q l) * direction (((k:ℝ)-(l:ℝ))*x)).re) x := by
  rw [show factorSquare s q = _ from funext (factorSquare_expansion s q)]
  apply HasDerivAt.fun_sum (A := fun k y =>
    ∑ l ∈ s, (q k * star (q l) * direction (((k:ℝ)-(l:ℝ))*y)).re)
  intro k _
  apply HasDerivAt.fun_sum (A := fun l y =>
    (q k * star (q l) * direction (((k:ℝ)-(l:ℝ))*y)).re)
  intro l _
  have d := direction_rate ((hasDerivAt_id' x).const_mul ((k:ℝ)-(l:ℝ)))
  rw [mul_one] at d
  have e := d.const_mul (q k * star (q l))
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x e).congr_deriv
  change (_ : ℂ).re = _
  congr 1
  ring

theorem factorSquare_differentiable (s : Finset ℤ) (q : ℤ → ℂ) :
    Differentiable ℝ (factorSquare s q) :=
  fun x => (factorSquare_deriv s q x).differentiableAt

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factorSquare_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factorSquare_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factorSquare_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factorSquare_differentiable
