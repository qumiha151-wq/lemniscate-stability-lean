import Migration.ReferenceForward

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow GeometricRate PhysicalModes MaterialOrbit.Forward ProjectedAngle MaterialGauge OneSided

/-- The actual radius inferred from the length of the closed reference. -/
def launchRadius := (∫x in 0..PhysicalModes.period,speed curve x)/PhysicalModes.period

theorem speed_correction (x:ℝ) : |speed curve x-8|≤8*‖discarded‖ := by
  let u:=direction (initialAngle x+Real.pi)
  have du: ‖u‖=1:=unit_direction _
  have d:deriv curve x=(8:ℂ)*(u+discarded):=by
    simpa only [curve,u,initialAngle,sub_neg_eq_add] using
      (reflected_deriv ((raw_smooth referenceModes).differentiable (by simp)) discarded center x).deriv
  have b:=abs_norm_sub_norm_le (u+discarded) u
  rw [add_sub_cancel_left,du] at b
  rw [speed,d,norm_mul,show ‖(8:ℂ)‖=(8:ℝ) from by norm_num]
  rw [show 8*‖u+discarded‖-8=8*(‖u+discarded‖-1) by ring,abs_mul,abs_of_pos (by norm_num : 0<(8:ℝ))]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

private theorem cont_speed : Continuous (speed curve):=by
  unfold speed
  exact (curve_smooth.continuous_deriv (by simp)).norm

theorem arclength_correction (x:ℝ) :
    |(∫s in 0..x,speed curve s)-8*x|≤8*‖discarded‖*|x| := by
  have est:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=x)
    (f:=fun y=>speed curve y-8) (C:=8*‖discarded‖) (fun y _=>speed_correction y)
  rw [intervalIntegral.integral_sub (f:=speed curve) (g:=fun _=>8) (cont_speed.intervalIntegrable ..)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,Real.norm_eq_abs] at est
  simpa only [mul_comm x 8] using est

theorem radius_correction : |launchRadius-8|≤8*‖discarded‖ := by
  have p:=PhysicalModes.period_pos
  rw [launchRadius,div_sub' p.ne',abs_div,abs_of_pos p]
  apply (div_le_iff₀ p).mpr
  simpa only [abs_of_pos p,mul_comm (8:ℝ) PhysicalModes.period] using arclength_correction PhysicalModes.period

variable {a b:ℝ} (D:ClosedMaterial a b) (ab:a<b) (per:D.period=PhysicalModes.period)
    (launch:D.position a=curve)

include launch in
private theorem fold_launch : (folded D ab.le).position 0=curve:=by
  change D.position (foldTime a b 0)=curve
  rwa [fold_start]

include per launch in
private theorem fold_radius : uniformRadius (folded D ab.le) PhysicalModes.period 0=launchRadius:=by
  change (∫s in 0..D.period,speed ((folded D ab.le).position 0) s)/_=_
  rw [fold_launch D ab launch,per]; rfl

include per launch in
/-- The actual material-to-uniform derivative differs from one by an
    explicit multiple of the mean of the concrete reference tangent. -/
theorem label_deriv_error (x:ℝ) :
    |deriv (uniformLabel (folded D ab.le) PhysicalModes.period 0) x-1|≤
      2*‖discarded‖/(1-‖discarded‖) := by
  let u:=uniformLabel (folded D ab.le) PhysicalModes.period 0 x
  have d:=uniformLabel_deriv (folded D ab.le) (mem_univ 0) PhysicalModes.period x
  rw [d.deriv,fold_radius D ab per launch,fold_launch D ab launch]
  change |(speed curve u)⁻¹*launchRadius-1|≤_
  have s:=speed_correction u
  have r:=radius_correction
  have p:0<speed curve u:=speed_pos regular u
  have m:0<1-‖discarded‖:=sub_pos.mpr discarded_lt_one
  have diff:|launchRadius-speed curve u|≤16*‖discarded‖:=by
    have tr:=abs_sub_le launchRadius 8 (speed curve u)
    rw [abs_sub_comm (8:ℝ)] at tr
    linarith only [tr,s,r]
  have lo:8*(1-‖discarded‖)≤speed curve u:=by linarith only [(abs_le.mp s).1]
  rw [mul_comm,←div_eq_mul_inv,div_sub_one p.ne',abs_div,abs_of_pos p]
  apply (div_le_div_iff₀ p m).mpr
  calc |launchRadius-speed curve u| * (1-‖discarded‖) ≤ 16*‖discarded‖*(1-‖discarded‖) :=
        mul_le_mul_of_nonneg_right diff m.le
       _=2*‖discarded‖*(8*(1-‖discarded‖)):=by ring
       _≤2*‖discarded‖*speed curve u:=mul_le_mul_of_nonneg_left lo (by positivity)

include per launch in
theorem label_displacement (x:ℝ) :
    |uniformLabel (folded D ab.le) PhysicalModes.period 0 x-x| ≤
      (2*‖discarded‖/(1-‖discarded‖))*|x| := by
  let A:=folded D ab.le
  let L:=uniformLabel A PhysicalModes.period 0
  have d (y:ℝ):HasDerivAt (fun z=>L z-z) (deriv L y-1) y:=
    ((uniformLabel_deriv A (mem_univ 0) PhysicalModes.period y).differentiableAt.hasDerivAt).sub
      (hasDerivAt_id y)
  have start:L 0=0:=by
    change invArc A 0 (uniformRadius A PhysicalModes.period 0*0)=0
    rw [mul_zero]
    simpa only [arc,spatialPrimitive,intervalIntegral.integral_same] using invArc_arc A (mem_univ 0) 0
  have bound:= (convex_univ : Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _=>(d z).hasDerivWithinAt) (fun z _=>label_deriv_error D ab per launch z)
    (mem_univ 0) (mem_univ x)
  simpa only [start,sub_zero,sub_self,Real.norm_eq_abs] using bound

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.label_deriv_error
