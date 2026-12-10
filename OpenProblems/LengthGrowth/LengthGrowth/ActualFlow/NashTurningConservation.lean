import LengthGrowth.ActualFlow.MaterialTurnContinuity
import LengthGrowth.ActualFlow.ArclengthCoercivity

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.ActualFlow

namespace PeriodicRegularPosition

/-- Signed total curvature in arclength agrees with the full material turn.
This uses the geometric period, including its covering multiplicity. -/
theorem nash_closed_turn_eq_material (p : PeriodicRegularPosition) :
    (∫s in 0..p.closedFrenetCurve.period,p.closedFrenetCurve.curvature s)=
      arcTurn p.position 0 p.period := by
  rw [p.closedFrenetCurve_period]
  simp_rw [p.closedFrenetCurve_curvature]
  exact p.integral_comp_inverse (curvature_smooth p.smooth p.regular).continuous

end PeriodicRegularPosition
namespace ForwardImmersion

/-- Total signed turn is constant from the initial slice onwards. -/
theorem nash_material_turn_conserved (c : ForwardImmersion) (hf : c.IsNormalFEF)
    {t:ℝ} (ht:0≤t) :
    arcTurn (c.position t) 0 c.period=arcTurn (c.position 0) 0 c.period := by
  rcases eq_or_lt_of_le ht with he|hp
  · rw [←he]
  let θ:=fun z=>arcTurn (c.position z) 0 c.period
  have ct : ContinuousOn θ (Icc 0 t) := by
    apply c.arcTurn_joint_continuous.comp (f:=fun z:ℝ=>(z,c.period))
      (continuous_id.prodMk continuous_const).continuousOn
    intro z hz
    exact ⟨hz.1,mem_univ _⟩
  have dt (z:ℝ) (hz:z∈Ioo (0:ℝ) t) : HasDerivAt θ 0 z := by
    have sm:=c.position_slice_smooth hz.1.le
    have reg:=c.immersion z hz.1.le
    have pp:=c.periodic z hz.1.le
    have per:=arcDerivative_periodic sm pp
      ((force_smooth sm reg).differentiable (by simp)) (force_periodic sm reg pp)
    have endpoint : arcDerivative (c.position z) (force (c.position z)) c.period=
      arcDerivative (c.position z) (force (c.position z)) 0 := by
      simpa only [zero_add] using per 0
    have flux:=c.interior.arcTurn_time_flux (c.interior_isNormalFEF hf) hz.1 0 c.period
    change HasDerivAt θ (arcDerivative (c.position z) (force (c.position z)) 0 -
      arcDerivative (c.position z) (force (c.position z)) c.period) z at flux
    simpa only [endpoint,sub_self] using flux
  obtain ⟨z,_,slope⟩:=exists_hasDerivAt_eq_slope θ (fun _=>(0:ℝ)) hp ct dt
  change (0:ℝ)=(θ t-θ 0)/(t-0) at slope
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp slope.symm).resolve_right (sub_ne_zero.mpr hp.ne'))

/-- The native arclength Frenet slice inherits the initial material turn. -/
theorem nash_closed_turn_at (c : ForwardImmersion) (hf : c.IsNormalFEF)
    {t:ℝ} (ht:0≤t) :
    (∫s in 0..(c.regularPositionAt ht).closedFrenetCurve.period,
      (c.regularPositionAt ht).closedFrenetCurve.curvature s)=arcTurn (c.position 0) 0 c.period :=
  (c.regularPositionAt ht).nash_closed_turn_eq_material.trans (c.nash_material_turn_conserved hf ht)

end ForwardImmersion
end LengthGrowth.ActualFlow
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.nash_closed_turn_at
