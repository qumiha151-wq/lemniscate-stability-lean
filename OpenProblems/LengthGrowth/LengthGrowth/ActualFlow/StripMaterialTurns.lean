import LengthGrowth.ActualFlow.StripTurningNumber
import LengthGrowth.ActualFlow.FifthRootWidthFlow

noncomputable section
open Set Complex MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow

private theorem change_arc_interval (p : PeriodicRegularPosition) {f : ℝ→ℝ} (hf : Continuous f)
    (a b : ℝ) : (∫s in p.arclength a..p.arclength b,f (p.arclengthInverse s)) =
      ∫u in a..b,f u*speed p.position u := by
  have eq:=intervalIntegral.integral_comp_mul_deriv
    (a:=a) (b:=b) (f:=p.arclength) (f':=speed p.position)
    (g:=fun s=>f (p.arclengthInverse s)) (fun u _=>p.arclength_hasDerivAt u)
    (speed_smooth p.smooth p.regular).continuous.continuousOn (hf.comp p.inverse_continuous)
  simpa only [Function.comp_apply,p.arclength_inverse_right] using eq.symm

namespace ForwardImmersion
variable (c : ForwardImmersion)

/-- On an actual material interval and at every physical time, each net turn
has a scale-invariant dissipative cost. Only this interval must fit the strip. -/
theorem material_turn_count_strip_cost {a b t r h : ℝ} (ab : a≤b) (ht : 0≤t) (hr : 0<r)
    {z : ℂ} (uz : ‖z‖=1) (fit : ∀u∈Icc a b,|(z*c.position t u).im-h|≤r) (n : ℕ)
    (turn : n*(2*Real.pi)≤|∫u in a..b,curvature (c.position t) u*speed (c.position t) u|) :
    n*((1:ℝ)/2^160)≤r^5*(∫u in a..b,force (c.position t) u^2*speed (c.position t) u) := by
  let cr:=c.rescaled r⁻¹ t (inv_pos.mpr hr) ht
  let p:=cr.regularPositionAt (t:=0) (by norm_num)
  have pos : p.position=scalePosition r⁻¹ (c.position t) := by
    funext u
    change cr.position 0 u=_
    simp only [cr,rescaled_position,zero_div,add_zero,scalePosition]
  have fit' s (hs : s∈Icc (p.arclength a) (p.arclength b)) :
      |(z*p.closedFrenetCurve.curve s).im-r⁻¹*h|≤1 := by
    let u:=p.arclengthInverse s
    have eu : p.arclength u=s := p.arclength_inverse_left s
    have hu : u∈Icc a b := ⟨p.arclength_strictMono.le_iff_le.mp (by rw [eu];exact hs.1),
      p.arclength_strictMono.le_iff_le.mp (by rw [eu];exact hs.2)⟩
    change |(z*p.position u).im-r⁻¹*h|≤1
    rw [pos]
    change |(z*(r⁻¹ • c.position t u)).im-r⁻¹*h|≤1
    rw [Complex.real_smul,show z*(((r⁻¹:ℝ):ℂ)*c.position t u)=
        ((r⁻¹:ℝ):ℂ)*(z*c.position t u) by ring]
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,←mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr hr)]
    simpa only [inv_mul_cancel₀ hr.ne',Complex.mul_im] using
      mul_le_mul_of_nonneg_left (fit u hu) (inv_pos.mpr hr).le
  have angle := change_arc_interval p (curvature_smooth p.smooth p.regular).continuous a b
  have cost := change_arc_interval p ((force_smooth p.smooth p.regular).continuous.pow 2) a b
  have A : (∫s in p.arclength a..p.arclength b,p.closedFrenetCurve.curvature s)=
      ∫u in a..b,curvature (c.position t) u*speed (c.position t) u := by
    simp_rw [p.closedFrenetCurve_curvature]
    rw [angle,pos]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [scalePosition_curvature (inv_pos.mpr hr),scalePosition_speed (inv_pos.mpr hr)]
    field_simp
  have D : (∫s in p.arclength a..p.arclength b,p.closedFrenetCurve.force s^2)=
      r^5*(∫u in a..b,force (c.position t) u^2*speed (c.position t) u) := by
    simp_rw [p.closedFrenetCurve_force]
    simp only [Pi.pow_apply] at cost
    rw [cost,pos,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [scalePosition_force (inv_pos.mpr hr),scalePosition_speed (inv_pos.mpr hr)]
    field_simp
  rw [←D]
  exact p.closedFrenetCurve.curvature_turn_count_strip_cost
    (p.arclength_strictMono.monotone ab) uz fit' n (A ▸ turn)

end ForwardImmersion
end LengthGrowth.ActualFlow
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.material_turn_count_strip_cost
