import LengthGrowth.ActualFlow.RowsFrequencyLift
import Mathlib.Analysis.Fourier.LpSpace
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows
open FourierTransform SchwartzMap LineDeriv
open scoped ContDiff
set_option maxHeartbeats 1000000

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem integrable_pair (φ : 𝓢(ℝ, ℂ)) {f : ℝ → E} (hf : MemLp f 2 volume) :
    Integrable (fun t => φ t • f t) volume :=
  memLp_one_iff_integrable.mp (hf.smul (φ.memLp 2 volume))

theorem pair (φ : 𝓢(ℝ, ℂ)) (u : Time E) :
    (∫ t : ℝ, φ t • u t) = ∫ ξ : ℝ, (𝓕⁻ φ) ξ • (𝓕 u) ξ := by
  rw [← Lp.toTemperedDistribution_apply,← Lp.toTemperedDistribution_apply,
    ← Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_apply,
    fourier_fourierInv_eq]

theorem pair_map (L : E →L[ℂ] F) (φ : 𝓢(ℝ, ℂ)) (u : Time E) :
    (∫ t : ℝ, φ t • L (u t)) = ∫ ξ : ℝ, (𝓕⁻ φ) ξ • L ((𝓕 u) ξ) := by
  simp_rw [← map_smul]
  rw [L.integral_comp_comm (integrable_pair φ (Lp.memLp u)),
    L.integral_comp_comm (integrable_pair (𝓕⁻ φ) (Lp.memLp (𝓕 u))),pair]

theorem pair_sum (L : E →L[ℂ] F) (φ : 𝓢(ℝ, ℂ)) (u : Time E) (f : Time F) :
    (∫ t : ℝ, φ t • (f t + L (u t))) =
      ∫ ξ : ℝ, (𝓕⁻ φ) ξ • ((𝓕 f) ξ + L ((𝓕 u) ξ)) := by
  have ho (ψ : 𝓢(ℝ, ℂ)) (v : Time E) : Integrable (fun t => ψ t • L (v t)) volume :=
    integrable_pair ψ (L.comp_memLp' (Lp.memLp v))
  simp_rw [smul_add]
  rw [integral_add (integrable_pair φ (Lp.memLp f)) (ho φ u),
    integral_add (integrable_pair (𝓕⁻ φ) (Lp.memLp (𝓕 f))) (ho (𝓕⁻ φ) (𝓕 u)),
    pair φ f,pair_map]

end

theorem test_derivative (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (𝓕⁻ (∂_{(1:ℝ)} φ)) ξ = -((2 * (Real.pi:ℂ) * ξ) * Complex.I) * (𝓕⁻ φ) ξ := by
  have h : (fun x : ℝ => x).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.fourierInv_lineDerivOp_eq]
  simp [h,Complex.real_smul]
  ring

theorem real_test (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ ψ : 𝓢(ℝ, ℂ), (∀ t : ℝ, ψ t = Complex.ofReal (φ t)) ∧
      ∀ t : ℝ, ∂_{(1:ℝ)} ψ t = Complex.ofReal (deriv φ t) := by
  have c : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  let ψ := c.toSchwartzMap (by fun_prop)
  refine ⟨ψ,fun t => rfl,fun t => ?_⟩
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,fderiv_apply_one_eq_deriv]
  exact ((hφ.differentiable (by simp) t).hasDerivAt.ofReal_comp).deriv

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.pair_sum
#print axioms LengthGrowth.RotatingFront.Rows.test_derivative
