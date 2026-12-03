import Migration.BendingVariation

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.Flow

/-- Curvature of the exactly closed primitive with derivative ρ(T−g),
where g is the discarded mean tangent. The metric is computed from the curve. -/
theorem projected_curvature {γ T : ℝ → ℂ} {ρ : ℝ} (hp : 0 < ρ) (g : ℂ)
    (v : ℝ → ℝ) (vel : ∀ x, deriv γ x = (ρ:ℂ)*(T x-g))
    (turn : ∀ x, HasDerivAt T ((v x:ℂ)*Complex.I*T x) x)
    (regular : ∀ x, T x-g ≠ 0) (unit : ∀ x, (T x).re^2+(T x).im^2=1)
    (x : ℝ) :
    curvature γ x = v x*(1-(conj g*T x).re)/(ρ*‖T x-g‖^3) := by
  let e := fun y=>‖T y-g‖⁻¹
  have speed_eq (y : ℝ) : speed γ y=ρ*‖T y-g‖ := by
    rw [speed,vel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have tangent_eq : tangent γ=fun y=>(e y:ℂ)*(T y-g) := by
    funext y
    rw [tangent,arcDerivative,vel,speed_eq,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul]
    simp only [e,Complex.ofReal_inv]
    have hr : (ρ:ℂ)≠0 := by exact_mod_cast hp.ne'
    field_simp [hr]
  have diff := (((turn x).sub_const g).differentiableAt.norm ℝ (regular x)).inv
    (norm_ne_zero_iff.mpr (regular x))
  have ed : HasDerivAt e (deriv e x) x := diff.hasDerivAt
  have td := ed.ofReal_comp.mul ((turn x).sub_const g)
  change HasDerivAt (fun y=>(e y:ℂ)*(T y-g)) _ x at td
  rw [curvature,tangent_eq,td.deriv,speed_eq]
  have den : ‖T x-g‖ ≠ 0 := norm_ne_zero_iff.mpr (regular x)
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,mul_one,add_zero,zero_add,sub_zero,e]
  field_simp [den,hp.ne']
  linear_combination v x * (unit x)

/-- The arclength force after projecting a nonclosed angular tangent to a closed
primitive. Here e is the inverse metric factor and c is the curvature factor.
The subscripts in eθ and cθ denote differentiation in the angular variable. -/
theorem projected_force_from_metric {γ : ℝ → ℂ} {ρ : ℝ} (hp : 0 < ρ)
    (v w j e eθ c cθ cθθ : ℝ → ℝ)
    (metric : ∀ x, (speed γ x)⁻¹ = e x / ρ)
    (shape : ∀ x, curvature γ x = v x * c x / ρ)
    (dv : ∀ x, HasDerivAt v (w x) x) (dw : ∀ x, HasDerivAt w (j x) x)
    (de : ∀ x, HasDerivAt e (eθ x * v x) x)
    (dc : ∀ x, HasDerivAt c (cθ x * v x) x)
    (dcθ : ∀ x, HasDerivAt cθ (cθθ x * v x) x) (x : ℝ) :
    ρ^3 * force γ x =
      (e x)^2 * c x * j x +
      (3*(e x)^2*cθ x + e x*eθ x*c x)*v x*w x +
      ((e x)^2*cθθ x + e x*eθ x*cθ x + (c x)^3/2)*(v x)^3 := by
  have grad (u : ℝ) :
      curvatureGradient γ u = e u * (w u*c u+(v u)^2*cθ u)/ρ^2 := by
    have h := (((dv u).mul (dc u)).div_const ρ)
    change HasDerivAt (fun y=>v y*c y/ρ) _ u at h
    unfold curvatureGradient arcDerivative
    rw [show curvature γ=(fun t=>v t*c t/ρ) from funext shape, h.deriv, metric]
    simp only [smul_eq_mul]
    field_simp [hp.ne']
  have h := (((de x).mul (((dw x).mul (dc x)).add (((dv x).pow 2).mul (dcθ x)))).div_const (ρ^2))
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply] at h
  unfold force curvatureSecond arcDerivative
  rw [show curvatureGradient γ=(fun t=>e t*(w t*c t+(v t)^2*cθ t)/ρ^2) from funext grad,
    h.deriv,metric,shape]
  simp only [smul_eq_mul]
  field_simp [hp.ne']
  ring

/-- The four coefficient bounds used to convert a closure defect into a
pointwise normal-velocity defect, including the tangential speed term. -/
theorem projected_normal_error {J A B D σ : ℝ}
    (jcap : |J| ≤ 7*σ) (acap : |A| ≤ 16*σ) (bcap : |B| ≤ 12*σ)
    (dcap : |D| ≤ (102/100)*σ) (v w j U : ℝ) :
    |J*j+A*(v*w)+B*v^3+D*U|
       ≤ σ*(7*|j|+16*|v*w|+12*|v|^3+(102/100)*|U|) := by
  have b0 := abs_add_le (J*j) (A*(v*w))
  have b1 := abs_add_le (J*j+A*(v*w)) (B*v^3)
  have b2 := abs_add_le (J*j+A*(v*w)+B*v^3) (D*U)
  have y0 := mul_le_mul_of_nonneg_right jcap (abs_nonneg j)
  have y1 := mul_le_mul_of_nonneg_right acap (abs_nonneg (v*w))
  have y2 := mul_le_mul_of_nonneg_right bcap (abs_nonneg (v^3))
  have y3 := mul_le_mul_of_nonneg_right dcap (abs_nonneg U)
  rw [abs_mul,abs_mul (A) (v*w)] at b0
  rw [abs_mul,abs_pow] at b1
  rw [abs_mul] at b2
  rw [abs_pow] at y2
  linarith only [b0,b1,b2,y0,y1,y2,y3]

end MigrationGeometry.Flow
#print axioms MigrationGeometry.Flow.projected_curvature
#print axioms MigrationGeometry.Flow.projected_force_from_metric
#print axioms MigrationGeometry.Flow.projected_normal_error
