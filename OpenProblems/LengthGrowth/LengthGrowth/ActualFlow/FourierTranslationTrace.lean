import LengthGrowth.ActualFlow.TranslationLengthHessian

noncomputable section
open MeasureTheory
namespace LengthGrowth.ActualFlow.RectangularSpectrum

/-- The two coordinate translations localized by one real scalar cutoff. -/
def translationTrace (c : ClosedFrenetCurve) (w : ℝ → ℝ) : ℝ :=
  ∫s in 0..c.period,graphHessianAt c (fun x => w x*(c.normal x).re) s +
    graphHessianAt c (fun x => w x*(c.normal x).im) s

/-- Sum over a sine-cosine pair, with its exact frequency penalty. -/
theorem fourier_translation_trace (c : ClosedFrenetCurve) (j : ℕ) (q : ℝ)
    (closes : q*c.period=(j:ℝ)*(2*Real.pi)) :
    translationTrace c (fun s => Real.cos (q*s)) +
    translationTrace c (fun s => Real.sin (q*s)) =
    -(∫s in 0..c.period,c.curvature s*c.force s) + c.period*q^4 + 7*q^2*c.energy := by
  let C := fun s : ℝ => Real.cos (q*s)
  let S := fun s : ℝ => Real.sin (q*s)
  have dC (s : ℝ) : HasDerivAt C (-q*S s) s := by
    simpa [C,S,mul_comm] using (((hasDerivAt_id s).const_mul q).cos)
  have dS (s : ℝ) : HasDerivAt S (q*C s) s := by
    simpa [C,S,mul_comm] using (((hasDerivAt_id s).const_mul q).sin)
  have dCC (s : ℝ) : HasDerivAt (fun x => -q*S x) (-q^2*C s) s :=
    ((dS s).const_mul (-q)).congr_deriv (by ring)
  have dSS (s : ℝ) : HasDerivAt (fun x => q*C x) (-q^2*S s) s :=
    ((dC s).const_mul q).congr_deriv (by ring)
  have pc : Function.Periodic C c.period := by
    intro s
    simp only [C,mul_add,closes,Real.cos_add_nat_mul_two_pi]
  have ps : Function.Periodic S c.period := by
    intro s
    simp only [S,mul_add,closes,Real.sin_add_nat_mul_two_pi]
  have cc : Continuous C := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have cs : Continuous S := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have ck:=c.curvature_continuous
  have cf:=c.force_continuous
  have tC:=localized_translation_hessians c dC dCC (continuous_const.mul cc) pc
    (show Function.Periodic (fun x => -q*S x) c.period from fun s => congrArg (fun a => -q*a) (ps s))
  have tS:=localized_translation_hessians c dS dSS (continuous_const.mul cs) ps
    (show Function.Periodic (fun x => q*C x) c.period from fun s => congrArg (fun a => q*a) (pc s))
  change translationTrace c C+translationTrace c S = _
  unfold translationTrace
  rw [tC,tS,←intervalIntegral.integral_add]
  · calc _ = ∫s in 0..c.period,-(c.curvature s*c.force s) + q^4 +
          (7*q^2/2)*(c.curvature s)^2 := by
            apply intervalIntegral.integral_congr
            intro s _
            have unit : S s ^ 2 + C s ^ 2 = 1 := Real.sin_sq_add_cos_sq _
            linear_combination (-c.curvature s*c.force s+q^4+7*q^2/2*(c.curvature s)^2)*unit
         _ = _ := by
            rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
                intervalIntegral.integral_neg,intervalIntegral.integral_const,
                intervalIntegral.integral_const_mul]
            · simp only [sub_zero,smul_eq_mul,ClosedFrenetCurve.energy]
              ring
            all_goals apply Continuous.intervalIntegrable; fun_prop
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Robust endpoint signs of the four-dimensional circle perturbation.
Here h = 1/m², x = (j/m)² for a Pell pair, and the final amplitude is
between zero and (8/5)h. These are the unweighted diagonal entries
before the positive Sobolev conjugation and the smaller spectral remainder. -/
theorem pell_circle_endpoint_margins {h A : ℝ} (hp : 0<h) (hs : h≤1/100)
    (an : 0≤A) (asmall : A≤(8/5)*h) :
    let x : ℝ := 1/2+h/2
    let P := fun y : ℝ => (y-1/2)*(y-2)
    let c := (4-7*x)/2
    h/2 ≤ P x + 6*h*c ∧ P x - 6*h*c ≤ -h/2 ∧
    P x + A*c ≤ -h/4 ∧ P x - A*c ≤ -h/4 ∧ 3*h ≤ P (4*x) := by
  dsimp
  have hh : h^2 ≤ h/100 := by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hs)]
  have ah : 0≤A*h := mul_nonneg an hp.le
  have ac : 0≤A*(4-7*(1/2+h/2))/2 := by
    apply div_nonneg (mul_nonneg an _) (by norm_num)
    linarith
  constructor
  · nlinarith only [hh,hp]
  constructor
  · nlinarith only [hh,hp]
  constructor
  · nlinarith only [ah,asmall,hh,hp]
  constructor
  · nlinarith only [ac,hh,hp]
  · nlinarith only [sq_nonneg h]

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.fourier_translation_trace
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.pell_circle_endpoint_margins
