import Migration.ScalarPolynomial

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


open ExactInitial.Packed
namespace Moments

set_option exponentiation.threshold 1024

theorem bound {q : ℝ → ℝ} (cq : Continuous q) (m : ℕ → ℤ)
    (hm : ∀ j ≤ 12, average (fun x => (q x)^j) = (m j:ℝ) / 2^(30*j))
    (ok : budget m) : ‖meanX (fun x => direction (q x))‖ ≤ 1/15 := by
  have d : 0 < (denominator:ℝ) := by norm_num [denominator]
  have a : (15:ℝ) * (|(evenPart m:ℝ)| + |(oddPart m:ℝ)| + (m 12:ℝ)) ≤ denominator := by
    unfold budget at ok
    exact_mod_cast ok
  have r : average (fun x => |q x|^12) / ((12:ℕ).factorial:ℝ) =
      (m 12:ℝ) / (denominator:ℝ) := by
    simp_rw [Even.pow_abs (by decide : Even 12)]
    rw [hm 12 le_rfl]
    norm_num [Nat.factorial,denominator]
    ring
  refine (mean_taylor 12 cq).trans ?_
  rw [taylor_average cq m hm,sum_formula,r,norm_div,
    show ‖(denominator:ℂ)‖ = (denominator:ℝ) from by
      rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d]]
  have v : ‖(evenPart m:ℂ) + (oddPart m:ℂ)*Complex.I‖ ≤
      |(evenPart m:ℝ)| + |(oddPart m:ℝ)| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_intCast,
      ← Complex.ofReal_intCast,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  rw [← add_div,div_le_iff₀ d]
  linarith only [a,v]

end Moments


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.bound
