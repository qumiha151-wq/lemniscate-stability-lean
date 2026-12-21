import Migration.Carrier.WavePrimitive

/-! # A vector position correction cancels the entire first-order velocity error in the spatial derivative -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y Z A B : ℝ → ℂ} {ε x : ℝ}

/-- The first correction is a two-component vector, with a tangential
component allowed. Here Z is Y' and A is Y''. -/
def placed (ε : ℝ) (Y Z A : ℝ → ℂ) (x : ℝ) :=
  (drift:ℂ)/ε * Y (ε*x) + P x * Z (ε*x) - (ε:ℂ)*Q x * A (ε*x)

def shape (x : ℝ) := - Q x * conj (T x)

def modulation (ε : ℝ) (Z B : ℝ → ℂ) (x : ℝ) :=
  Z (ε*x) + (ε:ℂ)^2 * (shape x * B (ε*x))

theorem shape_smooth : ContDiff ℝ ∞ shape :=
  Q_smooth.neg.mul (Complex.conjCLE.contDiff.comp T_smooth)

theorem shape_period : Function.Periodic shape (2*π) := by
  intro x
  rw [shape,shape,T_period x,Q_period x]

theorem shape_T (x : ℝ) : shape x * T x = -Q x := by
  rw [shape,mul_assoc,Complex.conj_mul',T_norm,Complex.ofReal_one,one_pow,mul_one]

theorem slow_d {z : ℂ} (d : HasDerivAt Z z (ε*x)) :
    HasDerivAt (fun y => Z (ε*y)) ((ε:ℂ)*z) x := by
  apply (d.scomp x ((hasDerivAt_id' x).const_mul ε)).congr_deriv
  rw [mul_one,Complex.real_smul]

theorem placed_d (b : ε ≠ 0) (f : ∀ y, HasDerivAt Y (Z y) y)
    (g : ∀ y, HasDerivAt Z (A y) y) (a : ∀ y, HasDerivAt A (B y) y) (x : ℝ) :
    HasDerivAt (placed ε Y Z A) (modulation ε Z B x * T x) x := by
  apply (((slow_d (ε:=ε) (x:=x) (f _)).const_mul ((drift:ℂ)/ε) |>.add
      ((P_d x).mul (slow_d (ε:=ε) (x:=x) (g _)))).sub
    (((Q_d x).const_mul (ε:ℂ)).mul (slow_d (ε:=ε) (x:=x) (a _)))).congr_deriv
  dsimp only [modulation]
  rw [add_mul,mul_assoc ((ε:ℂ)^2),mul_right_comm (shape x),shape_T]
  field_simp [Complex.ofReal_ne_zero.mpr b]
  ring

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.shape_T
#print axioms MigrationGeometry.Carrier.Modulation.placed_d
