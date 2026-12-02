import LengthGrowth.ActualFlow.NormalGraphHessian
import LengthGrowth.ActualFlow.PhysicalSaturationGap

noncomputable section
open MeasureTheory
namespace LengthGrowth.ActualFlow.RectangularSpectrum

/-- Pointwise second derivative of the actual normal graph energy density. -/
def graphHessianAt (c : ClosedFrenetCurve) (v : ℝ → ℝ) (s : ℝ) :=
  deriv (deriv (normalGraphDensity (c.curvature s) (c.curvature₁ s) (v s)
    (deriv v s) (deriv (deriv v) s))) 0

private theorem component_jets {w w1 w2 k p n t : ℝ → ℝ}
    (dw : ∀ s, HasDerivAt w (w1 s) s) (dg : ∀ s, HasDerivAt w1 (w2 s) s)
    (dk : ∀ s, HasDerivAt k (p s) s)
    (dn : ∀ s, HasDerivAt n (-k s*t s) s) (dt : ∀ s, HasDerivAt t (k s*n s) s) (s : ℝ) :
    deriv (fun x => w x*n x) s = w1 s*n s-w s*k s*t s ∧
    deriv (deriv (fun x => w x*n x)) s =
      (w2 s-w s*(k s)^2)*n s-(2*w1 s*k s+w s*p s)*t s := by
  let d := fun x => w1 x*n x-w x*k x*t x
  have hd (x : ℝ) : HasDerivAt (fun y => w y*n y) (d x) x := by
    apply ((dw x).mul (dn x)).congr_deriv
    dsimp [d]
    ring
  have d2 := (((dg s).mul (dn s)).sub (((dw s).mul (dk s)).mul (dt s)))
  rw [show deriv (fun x => w x*n x) = d from funext fun x => (hd x).deriv]
  constructor
  · rfl
  · rw [show deriv d s = _ from d2.deriv]
    simp only [Pi.mul_apply]
    ring

/-- Two coordinate normal graphs give exactly the negative localized
length rate, up to the two nonnegative derivatives of the test function. -/
theorem localized_translation_hessians (c : ClosedFrenetCurve) {w w1 w2 : ℝ → ℝ}
    (dw : ∀ s, HasDerivAt w (w1 s) s) (dg : ∀ s, HasDerivAt w1 (w2 s) s)
    (cc : Continuous w2) (per : Function.Periodic w c.period)
    (pg : Function.Periodic w1 c.period) :
    (∫ s in 0..c.period, graphHessianAt c (fun x => w x*(c.normal x).re) s +
      graphHessianAt c (fun x => w x*(c.normal x).im) s) =
    ∫ s in 0..c.period, -(w s)^2*c.curvature s*c.force s+
      (w2 s)^2+(7/2:ℝ)*(c.curvature s)^2*(w1 s)^2 := by
  let k := c.curvature
  let p := c.curvature₁
  let l := c.curvature₂
  let flux := fun s => (w s)^2*k s*p s+2*(k s)^2*w s*w1 s
  let rhs := fun s => -(w s)^2*k s*c.force s+(w2 s)^2+(7/2:ℝ)*(k s)^2*(w1 s)^2
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun s => (dw s).continuousAt
  have cg : Continuous w1 := continuous_iff_continuousAt.mpr fun s => (dg s).continuousAt
  have ck : Continuous k := c.curvature_continuous
  have cp : Continuous p := c.curvature₁_continuous
  have cl : Continuous l := c.curvature₂_continuous
  have cr : Continuous rhs := by dsimp [rhs]; have := c.force_continuous; fun_prop
  let dflux := fun s => ((2*w s*w1 s*k s+(w s)^2*p s)*p s+(w s)^2*k s*l s) +
    ((4*k s*p s*w s+2*(k s)^2*w1 s)*w1 s+2*(k s)^2*w s*w2 s)
  have df (s : ℝ) : HasDerivAt flux (dflux s) s := by
    have a := ((((dw s).pow 2).mul (c.curvature_deriv s)).mul (c.curvature₁_deriv s))
    have b := (((((c.curvature_deriv s).pow 2).const_mul 2).mul (dw s)).mul (dg s))
    apply (a.add b).congr_deriv
    dsimp [dflux,k,p,l]
    ring
  have cd : Continuous dflux := by dsimp [dflux]; fun_prop
  have zero := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=c.period)
    (fun s _ => df s) (cd.intervalIntegrable ..)
  have ends : flux c.period = flux 0 := by
    dsimp [flux,k,p]
    rw [show w c.period=w 0 by simpa using per 0,show w1 c.period=w1 0 by simpa using pg 0,
      show c.curvature c.period=c.curvature 0 by simpa using c.curvature_periodic 0,
      show c.curvature₁ c.period=c.curvature₁ 0 by simpa using c.curvature₁_periodic 0]
  rw [ends,sub_self] at zero
  have nr (s : ℝ) : HasDerivAt (fun x => (c.normal x).re)
      (-k s*(c.tangent s).re) s := by
    simpa [Function.comp_def,k] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (c.normal_deriv s)
  have ni (s : ℝ) : HasDerivAt (fun x => (c.normal x).im)
      (-k s*(c.tangent s).im) s := by
    simpa [Function.comp_def,k] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (c.normal_deriv s)
  have tr (s : ℝ) : HasDerivAt (fun x => (c.tangent x).re)
      (k s*(c.normal s).re) s := by
    simpa [Function.comp_def,k,ClosedFrenetCurve.normal] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (c.tangent_deriv s)
  have ti (s : ℝ) : HasDerivAt (fun x => (c.tangent x).im)
      (k s*(c.normal s).im) s := by
    simpa [Function.comp_def,k,ClosedFrenetCurve.normal] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (c.tangent_deriv s)
  have point (s : ℝ) : graphHessianAt c (fun x => w x*(c.normal x).re) s +
      graphHessianAt c (fun x => w x*(c.normal x).im) s = rhs s+dflux s := by
    have jr := component_jets dw dg c.curvature_deriv nr tr s
    have ji := component_jets dw dg c.curvature_deriv ni ti s
    have norm := Complex.sq_norm (c.tangent s)
    rw [c.tangent_unit] at norm
    have unit : (c.tangent s).re^2+(c.tangent s).im^2=1 := by
      simpa [Complex.normSq_apply,←sq,add_comm] using norm.symm
    simp only [graphHessianAt, normalGraphDensity_second, jr.1, jr.2, ji.1, ji.2]
    dsimp [rhs,dflux,k,p,l,ClosedFrenetCurve.force,ClosedFrenetCurve.normal]
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
      zero_sub,zero_add]
    linear_combination (((w2 s)^2 + 2*(c.curvature s)^2*w s*w2 s+
      (w s)^2*(c.curvature₁ s)^2-(1/2:ℝ)*(w s)^2*(c.curvature s)^4+
      (11/2:ℝ)*(w1 s)^2*(c.curvature s)^2+
      6*w s*w1 s*c.curvature s*c.curvature₁ s)) * unit
  calc
    _ = ∫ s in 0..c.period, rhs s+dflux s :=
      intervalIntegral.integral_congr (fun s _ => point s)
    _ = _ := by rw [intervalIntegral.integral_add (cr.intervalIntegrable ..)
                  (cd.intervalIntegrable ..),zero,add_zero]

end LengthGrowth.ActualFlow.RectangularSpectrum

namespace LengthGrowth.ActualFlow.ForwardImmersion
open RectangularSpectrum

/-- Along the physical normal flow the sum of the two projected translation
Hessians is the negative time derivative of its actual length. -/
theorem translation_hessians_length (c : ForwardImmersion) (flow : c.IsNormalFEF)
    {t : ℝ} (ht : 0 < t) :
    let f := (c.regularPositionAt ht.le).closedFrenetCurve
    (∫ s in 0..f.period, graphHessianAt f (fun x => (f.normal x).re) s+
      graphHessianAt f (fun x => (f.normal x).im) s) = -deriv c.length t := by
  let f := (c.regularPositionAt ht.le).closedFrenetCurve
  have h := localized_translation_hessians f (w := fun _ => (1:ℝ))
    (w1 := fun _ => (0:ℝ)) (w2 := fun _ => (0:ℝ)) (fun s => hasDerivAt_const s 1)
    (fun s => hasDerivAt_const s 0) continuous_const (fun _ => rfl) (fun _ => rfl)
  have rate : (∫ s in 0..f.period, f.curvature s*f.force s) = c.lengthRate t :=
    (c.regularPositionAt ht.le).arclength_integral_curvature_force
  rw [(c.length_hasDerivAt_normal flow ht).deriv, ←rate, ←intervalIntegral.integral_neg]
  simpa [neg_mul] using h

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.localized_translation_hessians
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.translation_hessians_length
