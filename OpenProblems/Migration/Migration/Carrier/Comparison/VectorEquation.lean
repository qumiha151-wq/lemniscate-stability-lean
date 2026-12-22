import Migration.Carrier.Terminal.RealizedProfile

/-! # The vector gauge, the original normal defect and covariance under similarities -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Comparison

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

/-- Unrotated spatial derivatives through order four, then the velocity. -/
def raw (X : ℝ → ℝ → ℂ) (t x : ℝ) : Fields :=
  let u := deriv (X t)
  (u x,deriv u x,deriv (deriv u) x,deriv (deriv (deriv u)) x,dt X t x)

def lowerTerm (q w : ℂ) := Modulation.cubic q (w-q^2) (-(3*q*w)+2*q^3)

def principal (p : Fields) :=
  p.2.2.2.1 / p.1 + Complex.I * (lowerTerm (p.2.1/p.1) (p.2.2.1/p.1) : ℂ)

def rate (p : Fields) :=
  p.2.2.2.2/p.1 + (speedScale p.1:ℂ) * principal p

/-- Vector error in a prescribed real tangential gauge. -/
def residual (g : ℝ) (p : Fields) := (rate p - (g:ℂ)) * p.1

theorem principal_im (p : Fields) :
    (principal p).im = Modulation.cubic (p.2.1/p.1)
      (Modulation.first p.1 p.2.1 p.2.2.1)
      (second p.1 p.2.1 p.2.2.1 p.2.2.2.1) := by
  simp only [principal,lowerTerm,Modulation.cubic,Modulation.first,second,
    Complex.add_im,Complex.sub_im,Complex.I_mul_im,Complex.ofReal_re,Complex.neg_im]
  ring

theorem normal_ratio (u : deriv γ x ≠ 0) (v : ℂ) :
    ‖deriv γ x‖ * (v / deriv γ x).im = inner ℝ (Flow.normal γ x) v := by
  rw [Flow.normal,normal_pair,tangent_ratio]
  have n := norm_ne_zero_iff.mpr u
  simp only [Flow.speed,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.div_ofReal_im]
  simp only [Complex.div_im,Complex.normSq_eq_norm_sq,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

theorem physical_rate (d : ContDiff ℝ 4 (X t)) (u : deriv (X t) x ≠ 0) :
    ‖deriv (X t) x‖ * (rate (raw X t x)).im = normalDefect X t x := by
  have l : ContDiff ℝ 3 (deriv (X t)) := Fourth.lower d
  have b : ‖deriv (X t) x‖^3 * Flow.force (X t) x = (principal (raw X t x)).im := by
    rw [principal_im]
    exact Fourth.force_cubic l u rfl (Fourth.log_first l u) (Fourth.log_second l u)
  have v : (raw X t x).1 = deriv (X t) x := rfl
  rw [rate,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,
    add_zero,mul_add,v,normal_ratio u,normalDefect,defect]
  congr 1
  rw [← b,speedScale_eq]
  have n := norm_ne_zero_iff.mpr u
  field_simp

theorem residual_normal (d : ContDiff ℝ 4 (X t)) (u : deriv (X t) x ≠ 0) (g : ℝ) :
    inner ℝ (Flow.normal (X t) x) (residual g (raw X t x)) = normalDefect X t x := by
  rw [← normal_ratio u,← physical_rate d u,residual,
    show (raw X t x).1 = deriv (X t) x from rfl,mul_div_cancel_right₀ _ u,
    Complex.sub_im,Complex.ofReal_im,sub_zero]

end

/-! ## Scaling a moving cell and choosing the real gauge by its reference velocity -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

theorem rate_real (d : ContDiff ℝ 4 (X t)) (u : deriv (X t) x ≠ 0) :
    normalDefect X t x = 0 ↔ rate (raw X t x) = ((rate (raw X t x)).re:ℂ) := by
  rw [← physical_rate d u,mul_eq_zero,or_iff_right (norm_ne_zero_iff.mpr u)]
  exact ⟨fun k => Complex.ext rfl k,fun k => by
    simpa only [Complex.ofReal_im] using congrArg Complex.im k⟩

theorem free_of_gauge (d : ContDiff ℝ 4 (X t)) (u : deriv (X t) x ≠ 0)
    (m : residual g (raw X t x) = 0) : normalDefect X t x = 0 := by
  rw [← residual_normal d u g,m,inner_zero_right]

theorem speed_scale_mul (z v : ℂ) : speedScale (z*v) = speedScale z * speedScale v := by
  rw [speedScale_eq,speedScale_eq,speedScale_eq,norm_mul,mul_pow,mul_inv]

theorem principal_rescale (d : ζ ≠ 0) (p : Fields) :
    principal (rescale ζ p) = principal p := by
  simp only [principal,rescale,mul_div_mul_left _ _ d]

theorem rate_rescale (d : ζ ≠ 0) (p : Fields) :
    rate (rescale ζ p) = (speedScale ζ:ℂ) * rate p := by
  rw [rate,principal_rescale d,rate]
  simp only [rescale,speed_scale_mul,Complex.ofReal_mul,mul_assoc,mul_add,
    mul_div_mul_left _ _ d,mul_div_assoc]

theorem frozen_gauge (d : ContDiff ℝ 4 (X t)) (u : deriv (X t) x ≠ 0)
    (f : normalDefect X t x = 0) (n : ζ ≠ 0) :
    residual (speedScale ζ * (rate (raw X t x)).re) (rescale ζ (raw X t x)) = 0 := by
  rw [residual,rate_rescale n,Complex.ofReal_mul,← (rate_real d u).mp f,sub_self,zero_mul]

def nonlinear (z a b : ℂ) :=
  (speedScale z:ℂ) * (Complex.I * (lowerTerm (a/z) (b/z) : ℂ) * z)

theorem residual_eq (g : ℝ) (u : z ≠ 0) (a b c v : ℂ) :
    residual g (z,a,b,c,v) =
      v + (speedScale z:ℂ)*c + nonlinear z a b - (g:ℂ)*z := by
  simp only [residual,rate,principal,nonlinear,sub_mul,add_mul,mul_assoc,
    div_mul_cancel₀ _ u,mul_add]
  ring

end

/-! ## Actual position and derivative data under a fixed Euclidean similarity -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

def copy (ζ : ℂ) (Z : ℝ → ℝ → ℂ) (t x : ℝ) :=
  ζ * (Z (speedScale ζ*t) x - Modulation.offset)

theorem first_copy (ζ : ℂ) (d : ContDiff ℝ 4 (Z (speedScale ζ*t))) :
    deriv (copy ζ Z t) = fun x => ζ * deriv (Z (speedScale ζ*t)) x := by
  funext x
  exact (((d.differentiable (by decide) x).hasDerivAt.sub_const Modulation.offset).const_mul ζ).deriv

theorem deriv_copy (ζ : ℂ) {u : ℝ → ℂ} (d : Differentiable ℝ u) :
    deriv (fun x => ζ * u x) = fun x => ζ * deriv u x :=
  funext fun x => ((d x).hasDerivAt.const_mul ζ).deriv

theorem velocity_copy (ζ : ℂ)
    (d : DifferentiableAt ℝ (fun s => Z s x) (speedScale ζ*t)) :
    dt (copy ζ Z) t x = ζ * speedScale ζ * dt Z (speedScale ζ*t) x := by
  have a := d.hasDerivAt.scomp t ((hasDerivAt_id' t).const_mul (speedScale ζ))
  have b := (a.sub_const Modulation.offset).const_mul ζ
  apply b.congr_deriv _ |>.deriv
  simp only [dt,mul_one,Complex.real_smul,mul_assoc]

theorem copy_data (ζ : ℂ) (d : ContDiff ℝ 4 (Z (speedScale ζ*t)))
    (u : DifferentiableAt ℝ (fun s => Z s x) (speedScale ζ*t)) :
    raw (copy ζ Z) t x = rescale ζ (raw Z (speedScale ζ*t) x) := by
  have a : ContDiff ℝ 3 (deriv (Z (speedScale ζ*t))) := Fourth.lower d
  have b : ContDiff ℝ 2 (deriv (deriv (Z (speedScale ζ*t)))) := Fourth.lower a
  have c : ContDiff ℝ 1 (deriv (deriv (deriv (Z (speedScale ζ*t))))) := Fourth.lower b
  simp only [raw,first_copy ζ d,deriv_copy ζ (a.differentiable (by decide)),
    deriv_copy ζ (b.differentiable (by decide)),deriv_copy ζ (c.differentiable (by decide)),
    velocity_copy ζ u,rescale]

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.physical_rate
#print axioms MigrationGeometry.Carrier.Comparison.residual_normal
#print axioms MigrationGeometry.Carrier.Comparison.free_of_gauge
#print axioms MigrationGeometry.Carrier.Comparison.rate_rescale
#print axioms MigrationGeometry.Carrier.Comparison.frozen_gauge
#print axioms MigrationGeometry.Carrier.Comparison.residual_eq
#print axioms MigrationGeometry.Carrier.Comparison.copy_data
