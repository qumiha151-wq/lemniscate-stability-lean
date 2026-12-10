import LengthGrowth.ActualFlow.CriticalDensityTime
import LengthGrowth.ActualFlow.PhysicalSaturationGap

noncomputable section
open Set MeasureTheory Filter FreeElasticScalar
open scoped Topology
namespace LengthGrowth.ActualFlow.ForwardImmersion

variable (c : ForwardImmersion)

/-- In unit-period arclength, this equals the mean square gradient of
the RMS-normalized curvature divided by the square of the RMS period. -/
def rmsGradientRatio {t : ℝ} (ht : 0≤t) : ℝ :=
  c.length t*(c.regularPositionAt ht).closedFrenetCurve.curvatureGradientSquare /
    (4*c.energy t^2)

private theorem rms_flux {t : ℝ} (ht : 0≤t) :
    2*c.energy t^2 ≤ c.length t*((c.regularPositionAt ht).closedFrenetCurve.curvatureGradientSquare
      + c.lengthRate t) := by
  let p := c.regularPositionAt ht
  let k := p.closedFrenetCurve
  have hg := k.curvature_gradient_identity
  have hv : (∫s in 0..k.period,k.curvature s*k.force s)=c.lengthRate t :=
    p.arclength_integral_curvature_force
  have hl : k.period=c.length t := rfl
  have he : k.energy=c.energy t := p.closedFrenetCurve_energy
  have h := LengthGrowth.interval_integral_mul_sq_le
    (f:=fun s=>k.curvature s^2) (g:=fun _ : ℝ=> (1:ℝ))
    (k.curvature_continuous.pow 2) continuous_const k.period_pos.le
  simp only [mul_one,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  have mass : (∫s in 0..k.period,k.curvature s^2)=2*c.energy t := by
    rw [←he]; unfold LengthGrowth.ClosedFrenetCurve.energy;ring
  simp_rw [←pow_mul] at h
  rw [mass] at h
  rw [hv] at hg
  change 2*c.energy t^2 ≤ c.length t*(k.curvatureGradientSquare+c.lengthRate t)
  rw [hg,sub_add_cancel,←hl]
  nlinarith only [h]

/-- Pointwise comparison to the dissipation scale, including slices of
negative product growth. All quantities come from the actual immersion. -/
theorem stress_deficit_le_gradient {t : ℝ} (ht : 0≤t) :
    Real.sqrt (c.normalizedProduct t)-c.stressScale t ≤
      (2*c.rmsGradientRatio ht)*Real.sqrt (c.normalizedProduct t) := by
  let E:=c.energy t
  let L:=c.length t
  let V:=c.lengthRate t
  let D:=c.dissipation t
  let x:=Real.sqrt (c.normalizedProduct t)
  let z:=c.stressScale t
  have ep : 0<E:=c.energy_pos ht
  have lp : 0<L:=c.length_pos ht
  have dn : 0≤D:=c.dissipation_nonneg t
  have xp : 0<x:=Real.sqrt_pos.mpr (mul_pos ep lp)
  have zn : 0≤z:=Real.sqrt_nonneg _
  have xx : x^2=E*L:=Real.sq_sqrt (mul_pos ep lp).le
  have zz : z^2*(2*E^2)=D*L^3 := (eq_div_iff (by positivity : 2*E^2≠0)).mp
    (Real.sq_sqrt (by positivity : 0≤D*L^3/(2*E^2)))
  have cs : V^2≤2*E*D:=c.lengthRate_sq_le ht
  have sq : (x*L*V)^2≤(z*(2*E^2))^2 := by
    calc
      _ = (E*L^3)*V^2 := by rw [mul_pow,mul_pow,xx];ring
      _ ≤ (E*L^3)*(2*E*D) := mul_le_mul_of_nonneg_left cs (by positivity)
      _ = (D*L^3)*(2*E^2) := by ring
      _ = (z*(2*E^2))^2 := by rw [←zz]; ring
  have vel := le_of_sq_le_sq sq (show 0≤z*(2*E^2) by positivity)
  have fd:=mul_le_mul_of_nonneg_left (c.rms_flux ht) xp.le
  let Q:=(c.regularPositionAt ht).closedFrenetCurve.curvatureGradientSquare
  change x*(2*E^2)≤x*(L*(Q+V)) at fd
  change x-z≤2*(L*Q/(4*E^2))*x
  field_simp [ep.ne']
  nlinarith only [vel,fd]

theorem length_energy_of_gradient_decay (hf : c.IsNormalFEF) {T p K U₀ : ℝ}
    (hT : 0≤T) (hp : 0<p) (hK : 0≤K)
    (cap : ∀t, (ht : T<t) → U₀≤c.normalizedProduct t → c.stressScale t<Real.sqrt (c.normalizedProduct t) →
      c.normalizedProduct t^p*c.rmsGradientRatio (hT.trans ht.le)≤K) :
    (∃ B : ℝ, 0<B ∧ ∀t≥T, c.length t≤B*fourthRoot (1+t)*(1+Real.log (1+t))^(1/(2*p))) ∧
      Tendsto c.energy atTop (𝓝 0) := by
  apply c.length_energy_of_power_deficit hf hT hp (H:=2*K) (U₀:=U₀) (by positivity)
  intro t ht high
  by_cases low : c.stressScale t<Real.sqrt (c.normalizedProduct t)
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (c.normalizedProduct_nonneg t) p)
      (sub_nonpos.mpr (le_of_not_gt low))).trans (by positivity)
  have h:=c.stress_deficit_le_gradient (hT.trans ht.le)
  have g:=mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (c.normalizedProduct_nonneg t) p)
  have e:=mul_le_mul_of_nonneg_right (cap t ht high low) (Real.sqrt_nonneg (c.normalizedProduct t))
  linarith only [g,e]

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.length_energy_of_gradient_decay
