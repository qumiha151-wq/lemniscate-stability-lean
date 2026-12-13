import Migration.ScalarFinal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate
set_option backward.isDefEq.respectTransparency false

variable (p : AngularPiece)

/-- In reverse time the elastic velocity is subtracted with opposite sign. -/
def mismatch (s x : ℝ) : ℂ :=
  p.localVelocity s x + AngleRecovery.velocity (p.f s) x

private theorem dt_joint :
    Continuous (fun z : ℝ × ℝ => deriv (fun u => centeredPrimitive (p.f u) z.2) z.1) := by
  have c := joint_smooth_deriv_time (f := fun u => centeredPrimitive (p.f u))
    isOpen_univ (centeredPrimitive_smooth p.sf).contDiffOn
  simpa using c.continuousOn

private theorem slice_smooth (s : ℝ) : ContDiff ℝ ∞ (p.f s) :=
  p.sf.comp (contDiff_const.prodMk contDiff_id)

/-- Differentiation of the centered primitive still gives zero spatial mean.
The angle is smooth for all parameter values, including both endpoints. -/
theorem derivative_time_mean (s : ℝ) :
    meanX (fun x => deriv (fun u => centeredPrimitive (p.f u) x) s) = 0 := by
  have d := integral_time (F := fun u => centeredPrimitive (p.f u))
    (D := fun t x => deriv (fun u => centeredPrimitive (p.f u) x) t)
    isOpen_univ (centeredPrimitive_smooth p.sf).continuous.continuousOn
    p.dt_joint.continuousOn (fun t _ x _ => by
      have sm : ContDiff ℝ ∞ (fun u => centeredPrimitive (p.f u) x) :=
        (centeredPrimitive_smooth p.sf).comp (contDiff_id.prodMk contDiff_const)
      exact (sm.differentiable (by simp) t).hasDerivAt) (mem_univ s)
  have eq : (fun t => ∫ x in (0:ℝ)..period, centeredPrimitive (p.f t) x) =
      fun _ => (0:ℂ) := funext fun t => centeredPrimitive_integral (p.slice_smooth t).continuous
  rw [eq] at d
  rw [meanX,d.unique (hasDerivAt_const s (0:ℂ)),zero_div]

private theorem elastic_cont (s : ℝ) : Continuous (AngleRecovery.velocity (p.f s)) := by
  have sm := p.slice_smooth s
  have v := smooth_jet sm 1
  have t : Continuous (tangentRate (p.f s)) :=
    ((integralStress_cont sm).sub continuous_const).sub (v.mul (smooth_jet sm 2))
  have n : Continuous (normalRate (p.f s)) :=
    ((smooth_jet sm 3).add ((v.pow 3).div_const 2)).neg
  have c : Continuous (fun x => direction (p.f s x)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp sm.continuous).mul
      continuous_const)
  exact (t.smul c).add (n.smul (continuous_const.mul c))

private theorem avg_plus {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    meanX (f + g) = meanX f + meanX g := by
  change meanX (fun x => f x + g x) = _
  rw [meanX,intervalIntegral.integral_add (hf.intervalIntegrable ..)
    (hg.intervalIntegrable ..),add_div]
  rfl

theorem mismatch_mean (s : ℝ) : meanX (p.mismatch s) = 0 := by
  have sm := p.slice_smooth s
  have c : Continuous (centeredPrimitive (p.f s)) :=
    (centeredPrimitive_smooth p.sf).continuous.comp (continuous_const.prodMk continuous_id)
  have b : Continuous (fun x => (logRate (p.f s):ℂ)*centeredPrimitive (p.f s) x) :=
    c.const_mul _
  have a : Continuous (fun _ : ℝ => -centerRate (p.f s)) := continuous_const
  have t : Continuous (fun x => deriv (fun u => centeredPrimitive (p.f u) x) s) :=
    p.dt_joint.comp (continuous_const.prodMk continuous_id)
  have z : meanX (fun x => (logRate (p.f s):ℂ)*centeredPrimitive (p.f s) x) = 0 := by
    rw [meanX,intervalIntegral.integral_const_mul,centeredPrimitive_integral sm.continuous,
      mul_zero,zero_div]
  have a0 : meanX (fun _ => -centerRate (p.f s)) = -centerRate (p.f s) := by
    rw [meanX,intervalIntegral.integral_const,sub_zero,Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr period_pos.ne')]
  refine (avg_plus ((a.add b).add t) (p.elastic_cont s)).trans ?_
  rw [avg_plus (a.add b) t,
    avg_plus a b,a0,z,p.derivative_time_mean,mean_velocity_eq_centerRate sm (p.pf s),
    add_zero,add_zero,neg_add_cancel]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.derivative_time_mean
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mismatch_mean
