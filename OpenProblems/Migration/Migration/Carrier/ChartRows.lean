import Migration.Carrier.JacobiChart

/-! # Cancellation of derivatives of the forcing in the first three rows -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}

namespace Chart
variable (j : Chart f a b x y)

def u (b x y : ℝ → ℝ) (s : ℝ) := b s - k s*h x y s

def w (a x y : ℝ → ℝ) (s : ℝ) :=
  -p s*h x y s - k s^2*v x y s - k s*a s

def z (a b x y : ℝ → ℝ) (s : ℝ) :=
  3/2*k s^3*h x y s - 3*k s*p s*v x y s - 2*p s*a s - k s^2*b s

def r (f a b x y : ℝ → ℝ) (s : ℝ) :=
  f s - 5/2*(k s^2*w a x y s + 2*k s*p s*u b x y s) -
    (3*p s^2-k s^4/2)*v x y s

include j

theorem u_d (s : ℝ) : HasDerivAt (u b x y) (w a x y s) s := by
  apply ((j.db s).sub ((k_d s).mul (j.h_d s))).congr_deriv
  unfold w
  ring

theorem w_d (s : ℝ) : HasDerivAt (w a x y) (z a b x y s) s := by
  apply ((((p_d s).neg.mul (j.h_d s)).sub
    (((k_d s).pow 2).mul (j.v_d s))).sub ((k_d s).mul (j.da s))).congr_deriv
  simp only [z,Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat]
  ring

theorem z_d (s : ℝ) : HasDerivAt (z a b x y) (r f a b x y s) s := by
  apply (((((((k_d s).pow 3).const_mul (3/2)).mul (j.h_d s)).sub
    ((((k_d s).const_mul 3).mul (p_d s)).mul (j.v_d s))).sub
    (((p_d s).const_mul 2).mul (j.da s))).sub (((k_d s).pow 2).mul (j.db s))).congr_deriv
  simp only [r,w,u,Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat]
  have p₀ := stress_pos
  linear_combination (norm := (field_simp; ring)) (2*(f s/(2*stress^2))) * stress_law s

end Chart

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chart.u_d
#print axioms MigrationGeometry.Carrier.Chart.w_d
#print axioms MigrationGeometry.Carrier.Chart.z_d
