import LengthGrowth.ActualFlow.CriticalCurvatureSpectrum

noncomputable section
open MeasureTheory
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- A slice of nonnegative energy-length product rate has a true normalized
fourth-moment excess bounded by twice the arclength gradient ratio. -/
theorem phase_defect_at_growth {t : ℝ} (ht : 0≤t)
    (growth : c.length t*c.dissipation t ≤ c.energy t*c.lengthRate t) :
    let k:=(c.regularPositionAt ht).closedFrenetCurve
    c.length t*(∫ s in 0..k.period,k.curvature s^4)/(4*c.energy t^2)-1≤
      2*c.rmsGradientRatio ht := by
  dsimp only
  let p:=c.regularPositionAt ht
  let k:=p.closedFrenetCurve
  let L:=c.length t
  let E:=c.energy t
  let V:=c.lengthRate t
  let D:=c.dissipation t
  have ep : 0<E:=c.energy_pos ht
  have lp : 0<L:=c.length_pos ht
  have cs : V^2≤2*E*D:=c.lengthRate_sq_le ht
  change L*D≤E*V at growth
  have upper : L*V ≤ 2*E^2 := by
    by_cases vp : 0<V
    · apply le_of_mul_le_mul_right (a:=V) _ vp
      nlinarith only [mul_le_mul_of_nonneg_left cs lp.le,mul_le_mul_of_nonneg_left growth ep.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos lp.le (le_of_not_gt vp)).trans (by positivity)
  have id:=k.curvature_gradient_identity
  have j : (∫s in 0..k.period,k.curvature s*k.force s)=V := p.arclength_integral_curvature_force
  rw [j] at id
  change L*(∫s in 0..k.period,k.curvature s^4)/(4*E^2)-1≤2*(L*k.curvatureGradientSquare/(4*E^2))
  rw [id]
  field_simp [ep.ne']
  linarith only [upper]

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.phase_defect_at_growth
