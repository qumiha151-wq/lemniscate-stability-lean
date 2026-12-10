import Migration.ProjectedInitialAngle

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.ProjectedAngle
open GeometricRate

private theorem realPart_lower (z:ℂ) : 1-‖z‖≤(1-z).re:=by
  simp only [Complex.sub_re,Complex.one_re]
  linarith only [z.re_le_norm]

private theorem norm_lower (z:ℂ) : 1-‖z‖≤‖1-z‖:=(realPart_lower z).trans (1-z).re_le_norm

/-- The argument of the closure factor is controlled all the way from
    zero correction to the specified complex displacement. -/
theorem corrected_error {g:ℂ} (small:‖g‖<1) (p:ℝ) :
    |corrected g p-p|≤‖g‖/(1-‖g‖) := by
  let w:ℂ:=g*direction (-p)
  have nw:‖w‖=‖g‖:=by simp [w,unit_direction]
  let Z:=fun r:ℝ=>1-(r:ℂ)*w
  have bound (r:ℝ) (hr:r∈Icc 0 1) : ‖(r:ℂ)*w‖≤‖g‖:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1,nw]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  have d (r:ℝ) (hr:r∈Icc 0 1):HasDerivAt (fun s=>Complex.log (Z s)) (-w/Z r) r:=by
    have dz:HasDerivAt Z (-w) r:=by
      simpa only [Z,Complex.ofReal_one,one_mul,id_eq] using ((hasDerivAt_id r).ofReal_comp.mul_const w).const_sub 1
    apply dz.clog_real (Or.inl ?_)
    exact (sub_pos.mpr ((bound r hr).trans_lt small)).trans_le (realPart_lower _)
  have est:= (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr=>(d r hr).hasDerivWithinAt) (C:=‖g‖/(1-‖g‖)) (fun r hr=>by
      rw [norm_div,norm_neg,nw]
      apply div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr small)
      exact (sub_le_sub_left (bound r hr) 1).trans (norm_lower _))
    (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
  have h:‖Complex.log (residual g p)‖≤‖g‖/(1-‖g‖):=by
    simpa [Z,w,residual] using est
  simpa [corrected,Complex.log_im] using (Complex.abs_im_le_norm _).trans h

/-- The derivative of the projected phase with respect to the raw
    phase differs from one by at most the same uniform amount. -/
theorem corrected_slope_error {g:ℂ} (small:‖g‖<1) (p:ℝ) :
    |deriv (corrected g) p-1|≤‖g‖/(1-‖g‖):=by
  let w:=g*direction (-p)
  have nw:‖w‖=‖g‖:=by simp [w,unit_direction]
  have dr:HasDerivAt (residual g) (Complex.I*w) p:=by
    have e:=((hasDerivAt_id p).neg.ofReal_comp.mul_const Complex.I).cexp
    apply ((e.const_mul g).const_sub 1).congr_deriv
    simp only [id_eq,Pi.neg_apply,Complex.ofReal_neg,Complex.ofReal_one,w,direction]
    ring
  have loc:=dr.clog_real (Or.inl (residual_pos small p))
  have im:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt p loc
  have cp:HasDerivAt (corrected g) (1+(Complex.I*w/residual g p).im) p:=by
    change HasDerivAt (fun t=>t+(residual g t).arg) _ p
    simpa only [Function.comp_apply,Complex.imCLM_apply,Complex.log_im,Pi.add_def,id_eq] using (hasDerivAt_id p).add im
  rw [cp.deriv,add_sub_cancel_left]
  apply (Complex.abs_im_le_norm _).trans
  rw [norm_div,norm_mul,Complex.norm_I,one_mul,nw]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr small)
  change 1-‖g‖≤‖1-w‖
  rw [←nw]
  exact norm_lower w

end MigrationGeometry.RestartDuhamel.ProjectedAngle
#print axioms MigrationGeometry.RestartDuhamel.ProjectedAngle.corrected_slope_error
