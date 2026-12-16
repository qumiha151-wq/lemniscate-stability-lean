import Migration.WaveFrame
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Base
variable (p : Base)

theorem smooth : ContDiff ℝ ∞ p.G := by
  rw [show p.G = fun x => -Real.sin x • p.X 0 + Real.cos x • p.G 0 from funext fun x => (p.exact x).2]
  fun_prop

theorem smoothM : ContDiff ℝ ∞ p.M := by
  have h := p.smooth.norm_sq ℝ
  rw [show p.M = fun x => ‖p.G x‖ ^ 2 from funext fun x => sq (p.G x)]
  exact h

theorem smoothC : ContDiff ℝ ∞ p.cosine := by
  have a : ContDiff ℝ ∞ (fun z => (p.G z).re) := Complex.reCLM.contDiff.comp p.smooth
  have b : ContDiff ℝ ∞ (fun z => (p.G z).im) := Complex.imCLM.contDiff.comp p.smooth
  exact ((a.pow 2).sub (b.pow 2)).div p.smoothM (fun x => (p.positive x).ne')

theorem smoothS : ContDiff ℝ ∞ p.sine := by
  have a : ContDiff ℝ ∞ (fun z => (p.G z).re) := Complex.reCLM.contDiff.comp p.smooth
  have b : ContDiff ℝ ∞ (fun z => (p.G z).im) := Complex.imCLM.contDiff.comp p.smooth
  exact ((contDiff_const.mul a).mul b).div p.smoothM (fun x => (p.positive x).ne')

def vector (P B : ℝ → ℝ) (z : ℝ) :=
  (P z / p.M z) • p.G z + B z • (Complex.I * p.G z)

theorem vector_scal (P B : ℝ → ℝ) (x : ℝ) : scal (p.G x) (p.vector P B x) = P x := by
  have h := (p.positive x).ne'
  simp [scal,vector]
  field_simp
  unfold M scal
  ring

theorem vector_area (P B : ℝ → ℝ) (x : ℝ) :
    area (p.G x) (p.vector P B x) = p.M x * B x := by
  simp only [area,vector,M,scal,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem smooth_vector {P B : ℝ → ℝ} (s : ContDiff ℝ ∞ P) (b : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (p.vector P B) :=
  ((s.div p.smoothM (fun z => (p.positive z).ne')).smul p.smooth).add
    (b.smul (contDiff_const.mul p.smooth))

theorem respond {u : ℝ → ℂ} (sm : ContDiff ℝ ∞ u) :
    ∃ f : Response p, f.U = u := by
  let d := fun z => -2 * scal (p.G z) (deriv u z) / p.M z
  let w := fun z => deriv u z + d z • p.G z
  let v := fun z => -u z + d z • p.X z - deriv w z
  have gu : Differentiable ℝ p.G := p.smooth.differentiable (by simp)
  have du : Differentiable ℝ (deriv u) :=
    (sm.deriv' (n := ∞)).differentiable (by simp)
  have dd : Differentiable ℝ d := by
    intro x
    apply DifferentiableAt.div
    · exact differentiableAt_const _ |>.mul
        (dscal (gu x).hasDerivAt (du x).hasDerivAt).differentiableAt
    · exact (p.first x).differentiableAt
    · exact (p.positive x).ne'
  have ww : Differentiable ℝ w := du.add (dd.smul gu)
  refine ⟨⟨u,v,w,d,?_,?_,?_⟩,rfl⟩
  · intro x
    unfold w
    rw [add_sub_cancel_right]
    exact (sm.differentiable (by simp) x).hasDerivAt
  · intro x
    have k : -u x - v x + d x • p.X x = deriv w x := by unfold v; abel
    rw [k]
    exact (ww x).hasDerivAt
  · intro x
    have h := (p.positive x).ne'
    unfold w d
    simp only [scal,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    field_simp
    unfold M scal
    ring

end Base

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Base.vector_scal
#print axioms MigrationGeometry.Wave.Plane.Base.respond
