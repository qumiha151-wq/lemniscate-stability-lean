import LengthGrowth.ActualFlow.RadialGoodTimes

noncomputable section
open Set
open scoped ContDiff
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.Coefficients

structure InitialPolar (D:ForwardImmersion) (R m:ℝ) (h:ℝ→ℝ) : Prop where
  scale_pos : 0<R
  multiplicity_pos : 0<m
  period_eq : D.period=period*m
  smooth : ContDiff ℝ ∞ h
  periodic : Function.Periodic h period
  initial : D.position 0=materialPolarPosition R (fun y=>1+h (y/m)) id
  small : moment m 1 (complexify h)<basinRadius

theorem InitialPolar.transverse {D R m h} (H:InitialPolar D R m h) : transverseAt D 0 := by
  let r:=fun y=>1+h (y/m)
  have sr:ContDiff ℝ ∞ r:=contDiff_const.add (H.smooth.comp (contDiff_id.div_const m))
  intro u
  have budget:|r u-1|+|deriv r u|≤1/2:=by
    have s:=(physical_slope_from_moment H.multiplicity_pos h H.smooth H.periodic u).trans H.small.le
    simpa only [r,add_sub_cancel_left] using s.trans (show basinRadius≤1/2 by norm_num [basinRadius])
  have bound:=material_chart_margin H.scale_pos (hasDerivAt_id u) zero_le_one
    ((sr.differentiable (by simp) u).hasDerivAt) budget
  have rep := H.initial
  change D.position 0=materialPolarPosition R r id at rep
  rw [←rep] at bound
  have nn:=norm_pos_iff.mpr (D.immersion 0 le_rfl u)
  change _ ∧ R*‖deriv (D.position 0) u‖≤_ at bound
  exact ⟨by linarith [H.scale_pos,bound.1],by linarith [mul_pos H.scale_pos nn,bound.2]⟩

theorem InitialPolar.lift {D R m h} (H:InitialPolar D R m h) (u:ℝ) :
    D.position 0 u=(‖D.position 0 u‖:ℂ)*axis u := by
  have rp:=positive_radius_of_moment H.multiplicity_pos h H.smooth H.periodic H.small.le (u/m)
  rw [H.initial]
  change R • (((1+h (u/m):ℝ):ℂ)*axis u)=
    (‖R • (((1+h (u/m):ℝ):ℂ)*axis u)‖:ℂ)*axis u
  rw [norm_smul,norm_mul,axis_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos H.scale_pos,abs_of_pos rp,Complex.real_smul,Complex.ofReal_mul,mul_assoc]

theorem transverse_of_atlas {D:ForwardImmersion} {U:Set ℝ} {A t:ℝ} (ht:t∈U) (pos:0≤t)
    (C:MaterialPolarChart U D.period A D.position) : transverseAt D t := by
  have rep (u) : D.position t u=(C.radius t (C.angle t u):ℂ)*axis (C.angle t u) := by
    simpa only [C.left_inverse t ht u] using C.radial_position t ht (C.angle t u)
  have normX (u):‖D.position t u‖=C.radius t (C.angle t u) := by
    rw [rep u,norm_mul,axis_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (C.radius_positive t ht _)]
  have normpos (u):0<‖D.position t u‖:=by rw [normX];exact C.radius_positive t ht _
  have repr (u):D.position t u=(‖D.position t u‖:ℂ)*axis (C.angle t u):=by rw [normX];exact rep u
  intro u
  have eq:=phase_derivative_quotient (norm_pos_iff.mp (normpos u)) ((D.position_slice_smooth pos).differentiable (by simp) u)
    ((joint_smooth_space_slice C.smooth_angle ht).differentiable (by simp) u) repr
  have ori:= C.orientation t ht u
  rw [eq] at ori
  exact ⟨normpos u,(div_pos_iff_of_pos_right (sq_pos_of_pos (normpos u))).mp ori⟩

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.InitialPolar.transverse
