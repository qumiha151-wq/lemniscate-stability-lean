import Migration.LabelSpeed
import Migration.LabelPrimitive
import Migration.ClosedProjectionForce
import Migration.ProjectionCoefficientGeometry

noncomputable section
open scoped ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open Flow GeometricRate ProjectedAngle
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def labelCurvature (ρ : ℝ) (g : ℂ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x * (1 - (g * direction (-(f x))).re) / (ρ * ‖direction (f x)-g‖^3)

def labelDeriv (ρ : ℝ) (g : ℂ) (f z : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ρ * ‖direction (f x)-g‖)⁻¹ * deriv z x

variable {Y : ℝ → ℂ} {ρ : ℝ} {g : ℂ} {f : ℝ → ℝ}

private theorem turn_rate (sf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (fun y => direction (f y))
      (Complex.ofReal (deriv f x)*Complex.I*direction (f x)) x := by
  have df := (sf.differentiable (by simp) x).hasDerivAt
  exact ((df.ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by unfold direction;ring)

private theorem direction_real (g : ℂ) (p : ℝ) :
    (conj g * direction p).re = (g * direction (-p)).re := by
  have neg : direction (-p) = conj (direction p) := by
    rw [direction,direction,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      Complex.ofReal_neg,neg_mul,mul_neg]
  rw [neg,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.conj_re,
    Complex.conj_im,neg_mul,mul_neg]

/-- Signed curvature computed in the raw label, with the unit normal iT. -/
theorem label_curvature (hp : 0 < ρ) (small : ‖g‖ < 1) (sf : ContDiff ℝ ∞ f)
    (vel : ∀ x, HasDerivAt Y ((ρ:ℂ)*(direction (f x)-g)) x) (x : ℝ) :
    curvature Y x = deriv f x * (1 - (g * direction (-(f x))).re) /
      (ρ * ‖direction (f x)-g‖^3) := by
  have unit (y : ℝ) : (direction (f y)).re^2 + (direction (f y)).im^2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (direction (f y))
    rw [unit_direction,one_pow,Complex.normSq_apply] at h
    simpa only [sq] using h
  rw [← direction_real]
  exact projected_curvature (T:=fun y => direction (f y)) hp g (deriv f)
    (fun y => (vel y).deriv) (turn_rate sf) (fun _ => norm_pos_iff.mp (factor_pos small _))
    unit x

theorem label_force (hp : 0 < ρ) (small : ‖g‖ < 1) (sf : ContDiff ℝ ∞ f)
    (vel : ∀ x, HasDerivAt Y ((ρ:ℂ)*(direction (f x)-g)) x) (x : ℝ) :
    let k := labelCurvature ρ g f
    let D := labelDeriv ρ g f
    force Y x = D (D k) x + k x ^ 3 / 2 := by
  have sk : curvature Y = labelCurvature ρ g f := funext (label_curvature hp small sf vel)
  have ds : (arcDerivative Y : (ℝ → ℝ) → ℝ → ℝ) = labelDeriv ρ g f := by
    funext z u
    rw [arcDerivative,speed,(vel u).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp]
    rfl
  unfold force curvatureSecond curvatureGradient
  rw [sk,ds]

open Flow.ClosureProjection

/-- Explicit expression in the first three raw derivatives, with all
metric coefficients evaluated at the same tangent direction. -/
theorem label_force_expanded (hp : 0 < ρ) (small : ‖g‖ < 1) (sf : ContDiff ℝ ∞ f)
    (vel : ∀ x, HasDerivAt Y ((ρ:ℂ)*(direction (f x)-g)) x) (x : ℝ) :
    let T := direction (f x)
    ρ^3 * force Y x = (e g T)^2 * c g T * deriv (deriv (deriv f)) x +
      (3*(e g T)^2*cθ g T + e g T*eθ g T*c g T)*deriv f x*deriv (deriv f) x +
      ((e g T)^2*cθθ g T + e g T*eθ g T*cθ g T + (c g T)^3/2)*(deriv f x)^3 := by
  let T := fun y => direction (f y)
  have met (y : ℝ) : (speed Y y)⁻¹ = e g (T y)/ρ := by
    rw [speed,(vel y).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    simp [T,e,div_eq_mul_inv]
  have shape (y : ℝ) : curvature Y y = deriv f y * c g (T y) / ρ := by
    rw [label_curvature hp small sf vel,← direction_real]
    unfold c R e T
    ring_nf
  have jet (y : ℝ) := spatial_jets T g y (deriv f y) (fun _ => unit_direction _)
    (turn_rate sf y) (norm_pos_iff.mp (factor_pos small _))
  have s₁ := (contDiff_infty_iff_deriv.mp sf).2
  have s₂ := (contDiff_infty_iff_deriv.mp s₁).2
  exact projected_force_from_metric hp (deriv f) (deriv (deriv f)) (deriv (deriv (deriv f)))
    (fun y => e g (T y)) (fun y => eθ g (T y)) (fun y => c g (T y)) (fun y => cθ g (T y))
    (fun y => cθθ g (T y)) met shape (fun y => (s₁.differentiable (by simp) y).hasDerivAt)
    (fun y => (s₂.differentiable (by simp) y).hasDerivAt) (fun y => (jet y).1)
    (fun y => (jet y).2.1) (fun y => (jet y).2.2) x

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.label_curvature
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.label_force
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.label_force_expanded
