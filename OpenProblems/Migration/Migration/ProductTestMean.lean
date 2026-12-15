import Migration.ProductTestEven

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open ExactInitial.Packed.Support

theorem even_cont (a : Table) : Continuous (realRow 0 a) :=
  continuous_iff_continuousAt.mpr fun x => (row_deriv a x).continuousAt

theorem even_mean (a : Table) (h : (moment true 0 a).1=0) :
    (∫ x in (0:ℝ)..period, realRow 0 a x) = 0 := by
  have e := mean_signal a 0
  apply_fun Complex.re at e
  rw [ExactInitial.average,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at e
  have v : (zpair (moment true 0 a)).re = 0 := by simp [zpair,h]
  have r := (mul_eq_zero.mp (e.trans v)).resolve_left (inv_ne_zero period_pos.ne')
  have c : Continuous (a.signal 0) := Table.wave_continuous ..
  have u := Complex.reCLM.intervalIntegral_comp_comm (μ:=volume) (a:=0) (b:=period)
    (c.intervalIntegrable ..)
  simp only [Complex.reCLM_apply] at u
  simp only [realRow_zero,intervalIntegral.integral_const_mul,u,r,mul_zero]

variable {m : ℕ} {a : FieldRows m}

theorem periodic_zero (b : Table) : realRow 0 b period = realRow 0 b 0 := by
  have y : Function.Periodic (b.signal 0) period := Table.wave_periodic _ _ _
  simpa only [realRow_zero,zero_add] using
    congrArg (fun z : ℂ => 2*z.re) (y 0)

theorem trial (h : ∀ i, (moment true 0 (a i)).1=0) (s : ℝ) :
    Trial (field a s) := by
  refine ⟨fun x => (field_deriv ..).differentiableAt,?_,?_,?_⟩
  · rw [derivative_eq]
    exact continuous_iff_continuousAt.mpr fun x => (field_deriv ..).continuousAt
  · simp only [field,line,periodic_zero]
  · have c (i : Fin m) : Continuous (fun x =>
        2*pathCheb (i.val+1) (1-2*s)*realRow 0 (a i.succ) x) :=
      continuous_const.mul (even_cont _)
    have e (i : Fin (m+1)) := even_mean _ (h i)
    unfold average field line
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      ((even_cont _).intervalIntegrable ..) ((continuous_finsetSum _ fun i _ => c i).intervalIntegrable ..),
      intervalIntegral.integral_finsetSum (fun i _ => (c i).intervalIntegrable ..)]
    simp only [intervalIntegral.integral_const_mul,e,mul_zero,Finset.sum_const_zero,add_zero,zero_div]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.even_mean
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.trial
