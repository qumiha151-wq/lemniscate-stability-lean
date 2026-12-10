import Migration.RestartFieldCoefficient
import Migration.RestartFieldPrimitive

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}
set_option backward.isDefEq.respectTransparency false

def spaceMean (g : ℝ→ℂ) : ℂ := (1/period:ℝ) • ∫s in (0:ℝ)..period,g s

theorem mean_coeff (g : ℝ→ℂ) : fourierCoeffOn period_pos g 0=spaceMean g := by
  rw [fourierCoeffOn_eq_integral]
  simp [spaceMean]

theorem mean_field (a:Spectrum h) (t:Icc (0:ℝ) h) : spaceMean (field a t)=a 0 t := by
  rw [←mean_coeff,coeff_field]

theorem primitive_actual (a:Spectrum h) (t:Icc (0:ℝ) h) (p:ℝ→ℂ)
    (dp:∀s,HasDerivAt p (field a t s-spaceMean (field a t)) s)
    (normalization:spaceMean p=0) : p=field (primitive a) t := by
  let u:=field (primitive a) t
  have remove (s:ℝ) : HasDerivAt (fun y=>p y-u y) 0 s := by
    have f:=dp s
    rw [mean_field] at f
    change HasDerivAt (p-field (primitive a) t) 0 s
    simpa only [sub_self] using f.sub (primitive_deriv a t s)
  let c:=p 0-u 0
  have constant : (fun y=>p y-u y)=(fun _=>c) := funext fun s=>
    is_const_of_deriv_eq_zero (fun z=>(remove z).differentiableAt) (fun z=>(remove z).deriv) s 0
  have m₁ := congrArg spaceMean constant
  have pc : Continuous p := continuous_iff_continuousAt.mpr (fun z=>(dp z).continuousAt)
  have uc : Continuous u := continuous_iff_continuousAt.mpr (fun z=>(primitive_deriv a t z).continuousAt)
  have um : spaceMean u=0 := (mean_field (primitive a) t).trans (primitive_zero a t)
  have scalar : (1/period:ℝ)*period=1 := one_div_mul_cancel period_pos.ne'
  have z : c=0 := by
    dsimp only [spaceMean] at m₁ normalization um
    rw [intervalIntegral.integral_sub (f:=p) (g:=u) (pc.intervalIntegrable ..) (uc.intervalIntegrable ..),
      intervalIntegral.integral_const,sub_zero,smul_smul,scalar,one_smul,smul_sub,normalization,um,sub_zero] at m₁
    exact m₁.symm
  funext s
  exact sub_eq_zero.mp ((congrFun constant s).trans z)

/-- Recover the Fourier coefficient of the physical angular nonlinearity
from the spatial derivatives of the rebuilt angle and any normalized primitive. -/
theorem coeff_physical_rhs (x:Spectrum h) (t:Icc (0:ℝ) h)
    (p:ℝ→ℂ) (n:ℤ)
    (dp:∀s,HasDerivAt p
      ((deriv (deriv (AngularReality.reconstructedAngle x t)) s)^2-
       (deriv (AngularReality.reconstructedAngle x t) s)^4/2-
       spaceMean (fun y=>(deriv (deriv (AngularReality.reconstructedAngle x t)) y)^2-
                         (deriv (AngularReality.reconstructedAngle x t) y)^4/2)) s)
    (zeroMean:spaceMean p=0) :
    fourierCoeffOn period_pos (fun s=>
      -(5/2:ℂ)*(deriv (AngularReality.reconstructedAngle x t) s)^2*
         deriv (deriv (AngularReality.reconstructedAngle x t)) s+
      deriv (AngularReality.reconstructedAngle x t) s*p s) n=angleRhs x n t := by
  have first : deriv (AngularReality.reconstructedAngle x t)=field (tangentRate x) t :=
    funext fun s=>(first_angle_deriv x t s).deriv
  have second : deriv (field (tangentRate x) t)=field (secondRate x) t :=
    funext fun s=>(second_angle_deriv x t s).deriv
  rw [first,second] at dp ⊢
  have H : field (stressSpectrum x) t=(fun y=>
      (field (secondRate x) t y)^2-(field (tangentRate x) t y)^4/2) := funext (stress_field x t)
  have pp := primitive_actual (stressSpectrum x) t p (fun s=>by
    rw [H];exact dp s) zeroMean
  rw [pp,←show field (angleRhs x) t=(fun s=>
      -(5/2:ℂ)*(field (tangentRate x) t s)^2*field (secondRate x) t s+
      field (tangentRate x) t s*field (primitive (stressSpectrum x)) t s)
      from funext (polynomial_field x t),coeff_field]

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.coeff_physical_rhs
