import Migration.Carrier.SmoothSelection
import Migration.CurveKinematics

/-! # An orientation-preserving similarity acts on positions, directions and speeds -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}

structure Similarity where
  scale : ℝ
  pos : 0 < scale
  rot : ℂ
  unit : ‖rot‖ = 1
  origin : ℂ

namespace Similarity
variable (S : Similarity)

def lin (z : ℂ) := (S.scale:ℂ) * (S.rot*z)
def point (z : ℂ) := S.origin + S.lin z
def curve (X : ℝ → ℂ) (x : ℝ) := S.point (X x)

theorem unit_dir (u : ‖v‖ = 1) : ‖S.rot*v‖ = 1 := by rw [norm_mul,S.unit,u,mul_one]

theorem lin_norm (z : ℂ) : ‖S.lin z‖ = S.scale * ‖z‖ := by
  rw [lin,norm_mul,norm_mul,S.unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos S.pos]

theorem cross (x y : ℂ) : conj (S.rot*x) * (S.rot*y) = conj x * y := by
  rw [map_mul,mul_mul_mul_comm,Complex.conj_mul',S.unit,Complex.ofReal_one,one_pow,one_mul]

theorem projected (v z : ℂ) : height (S.rot*v) (S.point z) =
    height (S.rot*v) S.origin + S.scale * height v z := by
  rw [height,point,lin,mul_add,Complex.add_re,mul_left_comm _ (S.scale:ℂ),cross,
    Complex.re_ofReal_mul,height,height]

theorem deriv_curve (X : ℝ → ℂ) (s : ℝ) : deriv (S.curve X) s = S.lin (deriv X s) := by
  unfold curve point lin
  rw [deriv_const_add,deriv_const_mul_field,deriv_const_mul_field]

theorem speed (X : ℝ → ℂ) (x : ℝ) : Flow.speed (S.curve X) x = S.scale * Flow.speed X x := by
  rw [Flow.speed,Flow.speed,deriv_curve,lin_norm]

theorem length (X : ℝ → ℂ) : Repeat.length (S.curve X) = S.scale * Repeat.length X := by
  simp only [Repeat.length,deriv_curve,lin_norm,intervalIntegral.integral_const_mul]

end Similarity
end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Similarity.length
#print axioms MigrationGeometry.Carrier.Gap.Similarity.projected
