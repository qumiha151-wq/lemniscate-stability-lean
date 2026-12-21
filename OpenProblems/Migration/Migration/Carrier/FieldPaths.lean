import Migration.Carrier.ActualFields

/-! # All five fields vary affinely under actual perturbations of the position -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {X H : ℝ → ℝ → ℂ} {τ x : ℝ}
variable {f g : ℝ → ℂ}

def varyCurve (f g : ℝ → ℂ) (s x : ℝ) := path (f x) (g x) s

def perturb (X H : ℝ → ℝ → ℂ) (s τ : ℝ) := varyCurve (X τ) (H τ) s

theorem curve_smooth (d : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (s : ℝ) :
    ContDiff ℝ ∞ (varyCurve f g s) := d.add (contDiff_const.mul b)

theorem vary_deriv (d : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (s : ℝ) :
    deriv (varyCurve f g s) = varyCurve (deriv f) (deriv g) s :=
  funext fun x => ((fast d x).add ((fast b x).const_mul (s:ℂ))).deriv

theorem vary_frame (d : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (s : ℝ) :
    frame (varyCurve f g s) = varyCurve (frame f) (frame g) s := by
  funext x
  rw [frame,vary_deriv d b]
  simp only [varyCurve,path,frame,add_mul,mul_assoc]

theorem fields_affine (d : ContDiff ℝ ∞ (X τ)) (b : ContDiff ℝ ∞ (H τ))
    (v : DifferentiableAt ℝ (fun t => X t x) τ)
    (w : DifferentiableAt ℝ (fun t => H t x) τ) (s : ℝ) :
    fields (perturb X H s) τ x = fields X τ x + s • fields H τ x := by
  have a := frame_smooth d
  have c := frame_smooth b
  have j : dt (perturb X H s) τ x = path (dt X τ x) (dt H τ x) s :=
    (v.hasDerivAt.add (w.hasDerivAt.const_mul (s:ℂ))).deriv
  simp only [fields,j]
  unfold perturb
  rw [vary_frame d b,vary_deriv a c,vary_deriv (smooth_deriv a) (smooth_deriv c),
    vary_deriv (smooth_deriv (smooth_deriv a)) (smooth_deriv (smooth_deriv c))]
  simp [varyCurve,path,Prod.smul_mk,Prod.mk_add_mk,Complex.real_smul]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.curve_smooth
#print axioms MigrationGeometry.Carrier.Modulation.vary_frame
#print axioms MigrationGeometry.Carrier.Modulation.fields_affine
