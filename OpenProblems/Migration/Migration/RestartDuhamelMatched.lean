import Migration.RestartDuhamelFromPDE
import Migration.RestartFieldBridge

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.PhysicalModes
namespace SmoothSlab
variable {h:ℝ} (c:SmoothSlab h)

def angularStress (g:ℝ→ℂ) (s:ℝ) := (deriv (deriv g) s)^2-(deriv g s)^4/2
def angularNonlinearity (g p:ℝ→ℂ) (s:ℝ) :=
  -(5/2:ℂ)*(deriv g s)^2*deriv (deriv g) s+deriv g s*p s

/-- A smooth classical solution of the pointwise angular PDE solves the
Fourier Picard equation. The normalized spatial primitive is characterized
by its ordinary derivative and zero mean; no modal identities are inputs. -/
theorem fixed_of_classical_angle (hh:0<h) (p:ℝ→ℝ→ℂ)
    (dp:∀t∈Ioo 0 h,∀s,HasDerivAt (p t)
      (angularStress (c.extend hh t) s-Field.spaceMean (angularStress (c.extend hh t))) s)
    (mean:∀t∈Ioo 0 h,Field.spaceMean (p t)=0)
    (cont:ContinuousOn (fun z:ℝ×ℝ=>angularNonlinearity (c.extend hh z.1) (p z.1) z.2)
      (Ioo 0 h ×ˢ Icc 0 period))
    (pde:∀t∈Ioo 0 h,∀s∈Icc 0 period,HasDerivAt (fun r=>c.extend hh r s)
      (angularNonlinearity (c.extend hh t) (p t) s-iteratedDeriv 4 (c.extend hh t) s) t) :
    picard hh (c.initialData hh) c.spectrum=c.spectrum := by
  refine c.fixed_of_pde hh cont ?_ pde ?_
  · intro t ht
    have cf:=c.smooth (projIcc 0 h hh.le t)
    have d₁ : Continuous (deriv (c.extend hh t)) := by
      simpa only [iteratedDeriv_one,extend] using cf.continuous_iteratedDeriv 1 (by norm_num)
    have d₂ : Continuous (deriv (deriv (c.extend hh t))) := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero,extend] using cf.continuous_iteratedDeriv 2 (by norm_num)
    have cp:=continuous_iff_continuousAt.mpr (fun s=>(dp t ht s).continuousAt)
    unfold angularNonlinearity
    fun_prop
  · intro t ht n
    let u:=projIcc 0 h hh.le t
    exact Field.coeff_rhs_of_angle c.spectrum u (c.angle u) (p t) (c.smooth u).continuous
      (c.periodic u) (fun i=>c.spectrum_apply i u) (dp t ht) (mean t ht) n

end SmoothSlab
end MigrationGeometry.RestartDuhamel.PhysicalModes
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab.fixed_of_classical_angle
