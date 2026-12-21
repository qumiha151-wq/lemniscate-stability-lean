import Migration.Carrier.SignedLap

/-! # Arclength differentiation changes by the orientation sign under signed coverings -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {F : ℝ → ℝ → ℂ} {X Y : ℝ → ℂ} {c x s t T : ℝ} {m n : ℤ}

def orientation (c : ℝ) := c / |c|

theorem orient_unit (r : c ≠ 0) : orientation c * orientation c = 1 := by
  rw [orientation,div_mul_div_comm,←sq,←sq,sq_abs,div_self (pow_ne_zero _ r)]

theorem lap_speed (c : ℝ) (X : ℝ → ℂ) (x : ℝ) :
    Flow.speed (lap c X) x = |c| * Flow.speed X (c*x) := by
  rw [Flow.speed,deriv_lap,norm_smul,Real.norm_eq_abs,Flow.speed]

theorem lap_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (X : ℝ → ℂ) (f : ℝ → E) :
    Flow.arcDerivative (lap c X) (lap c f) = orientation c • lap c (Flow.arcDerivative X f) := by
  funext x
  rw [Pi.smul_apply,Flow.arcDerivative,deriv_lap,lap_speed,lap,Flow.arcDerivative,
    smul_smul,smul_smul,orientation]
  congr 1
  rw [mul_inv_rev,div_eq_mul_inv]
  ring

theorem lap_tangent (c : ℝ) (X : ℝ → ℂ) :
    Flow.tangent (lap c X) = orientation c • lap c (Flow.tangent X) :=
  lap_arc c X X

theorem lap_normal (c : ℝ) (X : ℝ → ℂ) (x : ℝ) :
    Flow.normal (lap c X) x = orientation c • Flow.normal X (c*x) := by
  rw [Flow.normal,lap_tangent,Pi.smul_apply,lap,Flow.normal,mul_smul_comm]

theorem cross_sign (s a : ℝ) (v w : ℂ) :
    (conj (s • v) * (s • a • w)).im = (s*s)*a*(conj v*w).im := by
  rw [Complex.real_smul,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,
    show (s:ℂ)*conj v*(s*((a:ℂ)*w)) = ((s*s*a:ℝ):ℂ)*(conj v*w) by
      simp only [Complex.ofReal_mul]; ring,
    ← Complex.real_smul,Complex.smul_im,smul_eq_mul]

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.lap_arc
#print axioms MigrationGeometry.Carrier.Degree.lap_normal
#print axioms MigrationGeometry.Carrier.Degree.cross_sign
