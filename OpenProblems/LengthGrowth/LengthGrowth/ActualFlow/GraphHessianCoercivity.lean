import LengthGrowth.ActualFlow.TranslationLengthHessian

noncomputable section
open MeasureTheory
namespace LengthGrowth.ActualFlow.RectangularSpectrum

/-- A lower bound for the actual normal-graph Hessian in terms of curvature
alone. No derivative of curvature enters the right-hand side. -/
theorem graph_hessian_fourier_bound (c : ClosedFrenetCurve) {v j q : ℝ → ℝ}
    (dv : ∀ s, HasDerivAt v (j s) s) (dj : ∀ s, HasDerivAt j (q s) s)
    (cq : Continuous q) (pv : Function.Periodic v c.period) (pj : Function.Periodic j c.period) :
    (∫ s in 0..c.period, (q s)^2/2-(7/2:ℝ)*(c.curvature s)^4*(v s)^2) ≤
      ∫ s in 0..c.period, graphHessianAt c v s := by
  let k := c.curvature
  let p := c.curvature₁
  let flux := fun s => (k s)^2*v s*j s
  let dflux := fun s => (2*k s*p s*v s+(k s)^2*j s)*j s+(k s)^2*v s*q s
  let bound := fun s => (q s)^2/2-(7/2:ℝ)*(k s)^4*(v s)^2
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun s => (dv s).continuousAt
  have cj : Continuous j := continuous_iff_continuousAt.mpr fun s => (dj s).continuousAt
  have ck : Continuous k := c.curvature_continuous
  have cp : Continuous p := c.curvature₁_continuous
  have df (s : ℝ) : HasDerivAt flux (dflux s) s := by
    apply ((((c.curvature_deriv s).pow 2).mul (dv s)).mul (dj s)).congr_deriv
    dsimp [dflux,k,p]
    ring
  have ep : flux c.period = flux 0 := by
    dsimp [flux,k]
    rw [show c.curvature c.period=c.curvature 0 by simpa using c.curvature_periodic 0,
      show v c.period=v 0 by simpa using pv 0,show j c.period=j 0 by simpa using pj 0]
  have cb : Continuous bound := by dsimp [bound]; fun_prop
  have cd : Continuous dflux := by dsimp [dflux]; fun_prop
  have zero := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=c.period)
    (fun s _ => df s) (cd.intervalIntegrable ..)
  rw [ep,sub_self] at zero
  have coeff (s : ℝ) : graphHessianAt c v s =
      (q s)^2+4*(k s)^2*v s*q s+(k s)^4*(v s)^2+
      2*k s*p s*v s*j s+(3/2:ℝ)*(k s)^2*(j s)^2 := by
    simp only [graphHessianAt,normalGraphDensity_second,
      show deriv v = j from funext fun t => (dv t).deriv, (dj s).deriv]
    rfl
  have ch : Continuous (graphHessianAt c v) := by
    rw [funext coeff]
    fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) c.period_pos.le
    ((cb.add cd).intervalIntegrable 0 c.period) (ch.intervalIntegrable 0 c.period)
    (fun s _ => show bound s + dflux s ≤ graphHessianAt c v s by
      rw [coeff]
      dsimp [bound,dflux]
      nlinarith only [sq_nonneg (q s+3*(k s)^2*v s),sq_nonneg (k s*j s)])
  change (∫ s in 0..c.period, bound s + dflux s) ≤ _ at h
  rw [intervalIntegral.integral_add (f := bound) (g := dflux)
    (cb.intervalIntegrable ..) (cd.intervalIntegrable ..),zero,add_zero] at h
  exact h

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.graph_hessian_fourier_bound
