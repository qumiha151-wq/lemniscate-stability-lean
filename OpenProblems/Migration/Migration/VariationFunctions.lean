import Migration.VariationAlgebra
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {H : ℝ} {n : ℕ} {F : Family}

private theorem exp_eval (U : C(Icc (0:ℝ) H, ℂ)) (t : Icc (0:ℝ) H) :
    NormedSpace.exp U t = Complex.exp (U t) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℂ t)
    (ContinuousMap.evalCLM ℝ t).continuous U

/-- Complex exponentiation in the Banach algebra of continuous paths,
with a scalar pre-factor and a real linear observation. -/
private theorem regular_complex (p : Regular H F) (a : ℂ) (L : ℂ →L[ℝ] ℝ) :
    Regular H (fun z t => L (Complex.exp ((F z t:ℂ) * a))) := by
  obtain ⟨U,hu,eu⟩ := p
  let V := ContinuousLinearMap.compLeftContinuous ℝ (Icc (0:ℝ) H) Complex.ofRealCLM
  let P := ContinuousLinearMap.compLeftContinuous ℝ (Icc (0:ℝ) H) L
  let G := fun z => V (U z) * ContinuousMap.const _ a
  have sg : ContDiff ℝ ∞ G := (V.contDiff.comp hu).mul contDiff_const
  have se : ContDiff ℝ ∞ (NormedSpace.exp : C(Icc (0:ℝ) H, ℂ) → C(Icc (0:ℝ) H, ℂ)) :=
    AnalyticOnNhd.contDiff (fun u _ => NormedSpace.exp_analytic u)
  refine ⟨fun z => P (NormedSpace.exp (G z)), P.contDiff.comp (se.comp sg),?_⟩
  intro z t
  change L (NormedSpace.exp (G z) t) = _
  rw [exp_eval]
  change L (Complex.exp ((U z t:ℂ) * a)) = _
  rw [eu]

theorem Regular.exp (p : Regular H F) : Regular H (fun z t => Real.exp (F z t)) := by
  have h := regular_complex p 1 Complex.reCLM
  simpa only [Complex.reCLM_apply,mul_one,← Complex.ofReal_exp,Complex.ofReal_re] using h

theorem Regular.sin (p : Regular H F) : Regular H (fun z t => Real.sin (F z t)) := by
  simpa only [Complex.imCLM_apply,Complex.exp_ofReal_mul_I_im] using
    regular_complex p Complex.I Complex.imCLM

theorem Regular.cos (p : Regular H F) : Regular H (fun z t => Real.cos (F z t)) := by
  simpa only [Complex.reCLM_apply,Complex.exp_ofReal_mul_I_re] using
    regular_complex p Complex.I Complex.reCLM

theorem Jets.exp (p : Jets H n F) : Jets H n (fun z t => Real.exp (F z t)) := by
  induction n with
  | zero => exact p.regular.exp
  | succ n ih =>
    have e := ih p.down
    obtain ⟨s,G,d,q⟩ := p
    exact ⟨s.exp,_,fun z t ht => (d z t ht).exp,e.mul q⟩

private theorem trig (p : Jets H n F) :
    Jets H n (fun z t => Real.sin (F z t)) ∧ Jets H n (fun z t => Real.cos (F z t)) := by
  induction n with
  | zero => exact ⟨p.regular.sin,p.regular.cos⟩
  | succ n ih =>
    obtain ⟨sin,cos⟩ := ih p.down
    obtain ⟨s,G,d,q⟩ := p
    have neg : Jets H n (fun z t => -Real.sin (F z t)) := by
      simpa only [neg_one_mul] using (Jets.const H n (-1)).mul sin
    exact ⟨⟨s.sin,_,fun z t ht => (d z t ht).sin,cos.mul q⟩,
      ⟨s.cos,_,fun z t ht => (d z t ht).cos,neg.mul q⟩⟩

theorem Jets.sin (p : Jets H n F) : Jets H n (fun z t => Real.sin (F z t)) := (trig p).1

theorem Jets.cos (p : Jets H n F) : Jets H n (fun z t => Real.cos (F z t)) := (trig p).2

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.exp
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.sin
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.cos
