import Migration.Carrier.NormalGraph

/-! # The lifted angle and the speed of the varied curve -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

theorem speed_pos (h : 0 < V.along t s) : 0 < V.speed t s := by
  unfold speed; positivity

theorem polar {a b : ℝ} (h : 0 < a) :
    (↑(√(a^2+b^2)) : ℂ) * Complex.exp (↑(arctan (b/a)) * Complex.I) =
      (a:ℂ) + (b:ℂ) * Complex.I := by
  have k : √(1+(b/a)^2) = √(a^2+b^2)/a := by
    rw [show 1+(b/a)^2 = (a^2+b^2)/a^2 by field_simp,Real.sqrt_div (by positivity),
      Real.sqrt_sq h.le]
  have z : 0 < √(a^2+b^2) := by positivity
  rw [Complex.exp_ofReal_mul_I,Real.sin_arctan,Real.cos_arctan,k]
  push_cast
  have q : (↑(√(a^2+b^2)) : ℂ) ≠ 0 := by exact_mod_cast z.ne'
  have v : (a:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp

theorem tangent (h : 0 < V.along t s) :
    V.velocity t s = (V.speed t s : ℂ) * Complex.exp ((V.angle t s : ℂ)*Complex.I) := by
  have k : Complex.exp ((heading s:ℂ)*Complex.I) = T s := by
    rw [Complex.exp_ofReal_mul_I,heading_cos,heading_sin,T]
  rw [angle,Complex.ofReal_add,add_mul,Complex.exp_add,k,mul_comm (T s),← mul_assoc,
    speed,polar h,velocity,N]
  ring

theorem norm_d (h : 0 < V.along t s) : ‖deriv (V.graph t) s‖ = V.speed t s := by
  rw [(V.graph_d t s).deriv,V.tangent h,norm_mul,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (V.speed_pos h),mul_one]

theorem immersed (h : 0 < V.along t s) : deriv (V.graph t) s ≠ 0 :=
  norm_pos_iff.mp ((V.speed_pos h).trans_eq (V.norm_d h).symm)

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.tangent
#print axioms MigrationGeometry.Carrier.Jet.norm_d
#print axioms MigrationGeometry.Carrier.Jet.immersed
