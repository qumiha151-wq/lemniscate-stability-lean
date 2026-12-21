import Migration.Carrier.BendingDensity

/-! # Exact length and energy formulas for the macroscopic normalization -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {Z X : ℝ → ℂ} {x t r : ℝ} {n : ℕ}

def normalize (n : ℕ) (X : ℝ → ℂ) (s : ℝ) := ((n:ℂ)*(drift:ℂ))⁻¹ * X (n*s)
def fast (n : ℕ) (X : ℝ → ℂ) (s : ℝ) := data X (n*s)

theorem normalize_d (p : 0 < n) (d : Differentiable ℝ X) (s : ℝ) :
    deriv (normalize n X) s = ((drift⁻¹ : ℝ):ℂ) * deriv X (n*s) := by
  have e := hasDerivAt_id' s |>.const_mul (n:ℝ)
  have a := (d ((n:ℝ)*s)).hasDerivAt
  apply HasDerivAt.deriv
  apply ((a.scomp s e).const_mul ((n:ℂ)*(drift:ℂ))⁻¹).congr_deriv
  rw [Complex.real_smul,mul_one,Complex.ofReal_natCast,Complex.ofReal_inv]
  have u : (n:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ u]

theorem normalize_dd (p : 0 < n) (d : ContDiff ℝ 2 X) (s : ℝ) :
    deriv (deriv (normalize n X)) s =
      ((drift⁻¹ * n : ℝ):ℂ) * deriv (deriv X) (n*s) := by
  have c : ContDiff ℝ 1 (deriv X) := d.deriv'
  rw [funext (normalize_d p (d.differentiable (by decide)))]
  have a := (c.differentiable (by decide) ((n:ℝ)*s)).hasDerivAt
  apply HasDerivAt.deriv
  apply ((a.scomp s ((hasDerivAt_id' s).const_mul (n:ℝ))).const_mul
    ((drift⁻¹:ℝ):ℂ)).congr_deriv
  rw [Complex.real_smul,mul_one,Complex.ofReal_mul,mul_assoc]

theorem length_formula (p : 0 < n) (d : Differentiable ℝ X) :
    length (normalize n X) = drift⁻¹ * prim (fun s => ‖(fast n X s).1‖) (2*π) := by
  unfold length
  simp only [normalize_d p d,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr drift_pos),intervalIntegral.integral_const_mul]
  rfl

theorem energy_formula (p : 0 < n) (d : ContDiff ℝ 2 X) :
    energy (normalize n X) / (n:ℝ)^2 =
      drift / 2 * prim (fun s => density (fast n X s)) (2*π) := by
  have a (s : ℝ) : density (data (normalize n X) s) =
      ((n:ℝ)^2 / drift⁻¹) * density (fast n X s) := by
    rw [data,normalize_dd p d,normalize_d p (d.differentiable (by decide)),
      scaling _ _ (inv_pos.mpr drift_pos)]
    rfl
  unfold energy prim
  simp only [a,intervalIntegral.integral_const_mul]
  have b := drift_pos
  field_simp

end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.length_formula
#print axioms MigrationGeometry.Carrier.Repeat.energy_formula
