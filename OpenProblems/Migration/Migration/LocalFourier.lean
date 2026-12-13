import Migration.ScalarFinal

noncomputable section
open MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Division by zero gives zero for the missing constant of integration. -/
def zeroPrim (c : ℤ → ℂ) (k : ℤ) : ℂ := c k / ((k:ℂ)*Complex.I)

theorem factor_mean (S : Finset ℤ) (c : ℤ → ℂ) :
    meanX (factor S c) = if 0 ∈ S then c 0 else 0 := by
  rw [meanX, factor_integral, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr period_pos.ne')]

theorem factor_mean_re (S : Finset ℤ) (c : ℤ → ℂ) :
    average (fun x => (factor S c x).re) = (meanX (factor S c)).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (a:=0) (b:=period) (μ:=volume)
    ((factor_cont S c).intervalIntegrable ..)
  rw [average, meanX, Complex.div_ofReal_re]
  exact congrArg (fun r : ℝ => r / period) h

/-- Remove the zero mode before differentiating the finite primitive.
No symmetry of the coefficient table is required. -/
theorem factor_primitive (S : Finset ℤ) (c : ℤ → ℂ) :
    average (fun x => (factor S (zeroPrim c) x).re) = 0 ∧
    ∀ x, HasDerivAt (fun y => (factor S (zeroPrim c) y).re)
      ((factor S c x).re - average (fun y => (factor S c y).re)) x := by
  constructor
  · simp [factor_mean_re, factor_mean, zeroPrim]
  intro x
  have rem : factor S (fun k => (k:ℂ)*Complex.I*zeroPrim c k) x =
      factor S c x - meanX (factor S c) := by
    have h0 : meanX (factor S c) = ∑ k ∈ S, if k = 0 then c 0 else 0 := by
      simp [factor_mean]
    rw [h0, factor, factor, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk, direction]
    · have nz : (k:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
      rw [zeroPrim, mul_div_cancel₀ _ nz, if_neg hk, sub_zero]
  rw [factor_mean_re, ← Complex.sub_re, ← rem]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (factor_deriv S (zeroPrim c) x)

/-- The mean of a product pairs opposite signed frequencies. -/
theorem product_constant (S T : Finset ℤ) (c d : ℤ → ℂ) :
    meanX (fun x => factor S c x * factor T d x) =
      ∑ k ∈ S, c k * (if -k ∈ T then d (-k) else 0) := by
  let U : Finset ℤ := insert 0 ((S ×ˢ T).image fun z => z.1 + z.2)
  have hu : 0 ∈ U := Finset.mem_insert_self ..
  have closed (k : ℤ) (hk : k ∈ S) (l : ℤ) (hl : l ∈ T) : k+l ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(k,l),Finset.mem_product.mpr ⟨hk,hl⟩,rfl⟩)
  simp_rw [factor_mul S T U c d closed]
  rw [factor_mean, if_pos hu, convCoeff]
  simp only [zero_sub, mul_ite, mul_zero]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_mean
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_mean_re
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.factor_primitive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.product_constant
