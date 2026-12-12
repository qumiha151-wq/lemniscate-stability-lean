import LengthGrowth.ActualFlow.ReadLow

/-! Real weak time derivatives on a moving interval. A real test multiplied
by the inverse exponential weight removes the shift in the complex equation.
No reality assumption is needed on either of the two fields. -/

noncomputable section
open MeasureTheory Filter Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

def unweighted (R ω : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ z : Test R ω,
    let b := fun t x => (z.dt t x).re * u t x + (z.f (t,x)).re * v t x
    (∀ᵐ t ∂half, IntegrableOn (b t) (Ioc 0 (lengthAt R ω t))) ∧
    Integrable (fun t => ∫ x in Ioc 0 (lengthAt R ω t), b t x) half ∧
    (∫ t, (∫ x in Ioc 0 (lengthAt R ω t), b t x) ∂half) = 0

variable {R ω : ℝ}

namespace Test

private def projReal : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

private def factor (η : ℝ) (p : ℝ × ℝ) : ℂ := ↑(Real.exp (-η*p.1))

private theorem factor_smooth (η : ℝ) : ContDiff ℝ 1 (factor η) := by
  have h : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.exp (-η*p.1)) := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp h

def unweight (z : Test R ω) (η : ℝ) : Test R ω where
  f := factor η * (projReal ∘ z.f)
  smooth := (factor_smooth η).mul (projReal.contDiff.comp z.smooth)
  M := z.M
  pos := z.pos
  off := by
    intro t x h
    obtain ⟨hv,hd⟩ := z.off t x h
    have hp : fderiv ℝ (projReal ∘ z.f) (t,x) = 0 := by
      rw [(projReal.hasFDerivAt.comp (t,x)
        (z.smooth.differentiable one_ne_zero (t,x)).hasFDerivAt).fderiv, hd]
      simp
    rw [fderiv_mul ((factor_smooth η).differentiable one_ne_zero (t,x))
      ((projReal.contDiff.comp z.smooth).differentiable one_ne_zero (t,x)), hp]
    simp [hv]
    ext <;> simp

theorem unweight_dt (z : Test R ω) (η t x : ℝ) :
    (z.unweight η).dt t x =
      ((Real.exp (-η*t) * (-η) : ℝ) : ℂ) * ((z.f (t,x)).re : ℂ) +
      (Real.exp (-η*t) : ℂ) * ((z.dt t x).re : ℂ) := by
  have hp : HasDerivAt (fun r => (z.f (r,x)).re) (z.dt t x).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (z.dt_deriv t x)
  have he := (((hasDerivAt_id' t).const_mul (-η)).exp).ofReal_comp
  rw [mul_one] at he
  exact ((z.unweight η).dt_deriv t x).unique (he.mul hp.ofReal_comp)

theorem unweight_density (z : Test R ω) (η t x : ℝ) (p q : ℂ) :
    (density η ((z.unweight η).f (t,x)) ((z.unweight η).dt t x) p q).re =
      (z.dt t x).re * (Real.exp (-η*t) * p.re) +
      (z.f (t,x)).re * (Real.exp (-η*t) * q.re) := by
  rw [unweight_dt, show (z.unweight η).f (t,x) =
    (Real.exp (-η*t) : ℂ) * ((z.f (t,x)).re : ℂ) from rfl]
  simp only [density, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end Test

theorem WeakOn.unweight {η : ℝ} {F G : Forcing} (h : WeakOn R ω η F G) :
    unweighted R ω (fun t x => Real.exp (-η*t) * (F t x).re)
      (fun t x => Real.exp (-η*t) * (G t x).re) := by
  intro z
  let b := pairFn η (fun t x => (z.unweight η).f (t,x)) (z.unweight η).dt F G
  obtain ⟨hi,ht,hz⟩ := h (z.unweight η)
  have eq : (fun t => ∫ x in Ioc 0 (lengthAt R ω t), (b t x).re) =ᵐ[half]
      (fun t => (∫ x in Ioc 0 (lengthAt R ω t), b t x).re) := by
    filter_upwards [hi] with t h₁
    exact integral_re h₁
  have hb (t x : ℝ) : (z.dt t x).re * (Real.exp (-η*t) * (F t x).re) +
      (z.f (t,x)).re * (Real.exp (-η*t) * (G t x).re) = (b t x).re :=
    (z.unweight_density η t x (F t x) (G t x)).symm
  dsimp only
  simp_rw [hb]
  refine ⟨hi.mono (fun _ hh => Integrable.re hh), ht.re.congr eq.symm, ?_⟩
  exact (integral_congr_ae eq).trans ((integral_re ht).trans (congrArg Complex.re hz))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.unweight_dt
#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.unweight_density
#print axioms LengthGrowth.RotatingFront.Rows.Join.WeakOn.unweight
