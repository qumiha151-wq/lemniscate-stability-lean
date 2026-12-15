import Migration.RibbonPrimitive

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Let B approximate the square of the first derivative, and P
the primitive of the stress before removing the transport term. -/
def tolerance (k j h : ℝ) := h + j*(2*k^2+j)/2

structure Slice (f B P : ℝ → ℝ) (k m j d h : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  reflect : Square.Reflected f
  kp : 0 < k
  p : Trial P
  jn : 0 ≤ j
  dn : 0 ≤ d
  hn : 0 ≤ h
  v : ∀ x, |iteratedDeriv 1 f x| ≤ k
  u : ∀ x, |iteratedDeriv 3 f x| ≤ (27/40)*k^3
  square : ∀ x ∈ Icc 0 period, |iteratedDeriv 1 f x ^ 2 - B x| ≤ j
  slope : ∀ x ∈ Icc 0 period, |2*iteratedDeriv 1 f x*iteratedDeriv 2 f x-deriv B x| ≤ d
  stress : ∀ x ∈ Icc 0 period, |iteratedDeriv 2 f x ^ 2 - B x ^ 2/2 - m - deriv P x| ≤ h
  mass : 2*jetEn 2 f - period*m + period*tolerance k j h ≤ 50*k^3

namespace Slice
variable {f B P : ℝ → ℝ} {k m j d h : ℝ} (w : Slice f B P k m j d h)
include w

theorem good : 0 ≤ tolerance k j h :=
  add_nonneg w.hn (div_nonneg (mul_nonneg w.jn (add_nonneg (by positivity) w.jn)) (by norm_num))

theorem budget {x : ℝ} (hx : x ∈ Icc 0 period) :
    |AngleRecovery.stress f x - m - deriv P x| ≤ tolerance k j h := by
  let v := iteratedDeriv 1 f x
  let c := iteratedDeriv 2 f x
  have cap : |v^2| ≤ k^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (w.v x) 2
  have plus : |v^2+B x| ≤ 2*k^2+j := by
    rw [show v^2+B x = 2*v^2-(v^2-B x) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add (mul_le_mul_of_nonneg_left cap (by norm_num)) (w.square x hx)
  change |c^2-v^4/2 - m - deriv P x| ≤ _
  rw [show c^2-v^4/2 - m - deriv P x =
    c^2-B x^2/2 - m - deriv P x - (v^2-B x)*(v^2+B x)/2 by ring]
  apply (abs_sub ..).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
  exact add_le_add (w.stress x hx) (div_le_div_of_nonneg_right
    (mul_le_mul (w.square x hx) plus (abs_nonneg _) w.jn) (by norm_num))

theorem mean : |logRate f - m| ≤ tolerance k j h :=
  w.p.bound w.smooth (fun _ hx => w.budget hx)

theorem primitive {x : ℝ} (hx : x ∈ Icc 0 period) : |ramp f x - P x| ≤ 16*tolerance k j h :=
  w.p.compare (m:=m) w.smooth (fun _ hy => w.budget hy) w.good hx

theorem mirror : Square.MirrorCheck k f := by
  refine ⟨⟨?_,?_⟩,w.smooth,w.reflect,?_⟩
  · intro x
    rw [Square.rootJet,abs_div,pow_one,abs_of_pos w.kp,div_le_iff₀ w.kp,one_mul]
    exact w.v x
  · intro x
    rw [Square.rootJet,abs_div,abs_of_pos (pow_pos w.kp 3),div_le_iff₀ (pow_pos w.kp 3)]
    exact w.u x
  · rw [Square.stressMass]
    linarith only [w.mass,mul_le_mul_of_nonneg_left (abs_le.mp w.mean).1 period_pos.le]

end Slice

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Slice.good
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Slice.budget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Slice.mean
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Slice.primitive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Slice.mirror
