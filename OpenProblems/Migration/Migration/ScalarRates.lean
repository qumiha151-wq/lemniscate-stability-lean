import Migration.FactorFinal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- Mean stress. Its negative is the logarithmic radius derivative. -/
def logRate (f : ℝ → ℝ) : ℝ := average (stress f)

/-- Subtract the mean from the stress primitive before removing the
product of the first two derivatives. -/
def scalarU (f : ℝ → ℝ) : ℝ → ℝ := tangentRate f

/-- Mean tangential transport in the fixed coordinate. -/
def centerRate (f : ℝ → ℝ) : ℂ :=
  meanX (fun x => (scalarU f x : ℂ) * direction (f x))

section Joint
variable {f : ℝ → ℝ → ℝ}

theorem logRate_smooth (sf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun s => logRate (f s)) := by
  have p := Jets.frozen (H:=0) sf 0
  have v : ContDiff ℝ ∞ (Function.uncurry (fun s => stress (f s))) :=
    p.stress.regular.slice_smooth (t:=0) ⟨le_rfl,le_rfl⟩
  have a := label_primitive v
  unfold logRate average
  exact (a.comp (contDiff_id.prodMk (contDiff_const (c:=period)))).div_const period

theorem scalarU_smooth (sf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => scalarU (f z.1) z.2) := by
  have p := Jets.frozen (H:=0) sf 0
  have q := (p.primitive_stress.sub p.primitive_stress.meanXParam).sub
    ((p.jetX 1).mul (p.jetX 2))
  exact q.regular.slice_smooth (t:=0) ⟨le_rfl,le_rfl⟩

theorem centerRate_smooth (sf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun s => centerRate (f s)) := by
  let V := fun s x => (scalarU (f s) x : ℂ) * direction (f s x)
  have v : ContDiff ℝ ∞ (Function.uncurry V) :=
    (Complex.ofRealCLM.contDiff.comp (scalarU_smooth sf)).mul
      (((Complex.ofRealCLM.contDiff.comp sf).mul contDiff_const).cexp)
  exact ((complex_primitive v).comp (contDiff_id.prodMk (contDiff_const (c:=period)))).div_const
    (period:ℂ)

end Joint

variable {f : ℝ → ℝ}

theorem scalarU_deriv (sm : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (scalarU f) (-logRate f + normalRate f x * iteratedDeriv 1 f x) x :=
  (frame_rate_derivatives (sm.of_le (by decide)) x).1

theorem scalarU_periodic (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) :
    Function.Periodic (scalarU f) period := by
  let h := fun x => stress f x - average (stress f)
  have ch : Continuous (stress f) := continuous_stress (sm.of_le (by decide))
  have c : Continuous h := ch.sub continuous_const
  have p : Function.Periodic h period := by
    intro x
    simp only [h,stress,periodic_jet per 1 x,periodic_jet per 2 x]
  have z : (∫ x in (0:ℝ)..period, h x) = 0 := by
    unfold h
    rw [intervalIntegral.integral_sub (ch.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,average,
      mul_div_cancel₀ _ period_pos.ne',sub_self]
  intro x
  have v : integralStress f (x+period) = integralStress f x := by
    simpa only [integralStress,zero_add,z,add_zero] using
      p.intervalIntegral_add_eq_add 0 x (fun a b => c.intervalIntegrable a b)
  simp only [scalarU,tangentRate,v,periodic_jet per 1 x,periodic_jet per 2 x]

theorem scalarU_integral (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) :
    (∫ x in (0:ℝ)..period, scalarU f x) = 0 := by
  have c := integralStress_cont sm
  have cp : Continuous (fun x => iteratedDeriv 1 f x * iteratedDeriv 2 f x) :=
    (smooth_jet sm 1).mul (smooth_jet sm 2)
  have c₀ : Continuous (fun x => integralStress f x - average (integralStress f)) :=
    c.sub continuous_const
  have product (x : ℝ) : HasDerivAt (fun y => (iteratedDeriv 1 f y)^2/2)
      (iteratedDeriv 1 f x * iteratedDeriv 2 f x) x := by
    apply (((diff_jet sm 1 x).pow 2).div_const 2).congr_deriv
    norm_num
    ring
  unfold scalarU tangentRate
  rw [intervalIntegral.integral_sub (c₀.intervalIntegrable ..)
    (cp.intervalIntegrable ..),intervalIntegral.integral_sub (c.intervalIntegrable ..)
    intervalIntegrable_const, intervalIntegral.integral_const,sub_zero,smul_eq_mul,average,
    mul_div_cancel₀ _ period_pos.ne',sub_self,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => product x)
      (cp.intervalIntegrable ..),jet_edge per 1,sub_self,sub_self]

theorem scalarU_average (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) :
    average (scalarU f) = 0 := by
  rw [average,scalarU_integral sm per,zero_div]

/-- A primitive of the normal component is the periodic bending stress. -/
private def normalPrimitive (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  (-((iteratedDeriv 2 f x : ℝ) : ℂ)*Complex.I - ((iteratedDeriv 1 f x : ℝ) : ℂ)^2/2) *
    direction (f x)

private theorem normalPrimitive_deriv (sm : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (normalPrimitive f)
      ((normalRate f x : ℂ) * (Complex.I * direction (f x))) x := by
  have d := direction_rate (show HasDerivAt f (iteratedDeriv 1 f x) x by
    simpa only [iteratedDeriv_zero] using diff_jet sm 0 x)
  have v := (diff_jet sm 1 x).ofReal_comp
  have w := (diff_jet sm 2 x).ofReal_comp
  apply (((w.neg.mul_const Complex.I).sub ((v.pow 2).div_const 2)).mul d).congr_deriv
  simp only [normalRate, Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.ofReal_div,Complex.ofReal_ofNat,Pi.neg_apply,Pi.pow_apply,Pi.sub_apply,Nat.reduceAdd]
  linear_combination -((iteratedDeriv 2 f x : ℝ) : ℂ) * ((iteratedDeriv 1 f x : ℝ) : ℂ) *
    direction (f x) * Complex.I_mul_I

theorem normalRate_integral (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) :
    (∫ x in (0:ℝ)..period, (normalRate f x : ℂ) * (Complex.I * direction (f x))) = 0 := by
  have start : f period = f 0 := by simpa only [zero_add] using per 0
  have seam : normalPrimitive f period = normalPrimitive f 0 := by
    simp only [normalPrimitive,jet_edge per,start]
  have c : Continuous (normalRate f) :=
    ((smooth_jet sm 3).add (((smooth_jet sm 1).pow 3).div_const 2)).neg
  have t : Continuous (fun x => direction (f x)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp sm.continuous).mul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => normalPrimitive_deriv sm x)
    (((Complex.continuous_ofReal.comp c).mul (continuous_const.mul t)).intervalIntegrable ..),
    seam,sub_self]

theorem mean_velocity_eq_centerRate (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) :
    meanX (velocity f) = centerRate f := by
  have t : Continuous (fun x => direction (f x)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp sm.continuous).mul continuous_const)
  have u : Continuous (scalarU f) :=
    continuous_iff_continuousAt.mpr fun x => (scalarU_deriv sm x).continuousAt
  have n : Continuous (normalRate f) :=
    ((smooth_jet sm 3).add (((smooth_jet sm 1).pow 3).div_const 2)).neg
  unfold centerRate meanX
  change ((∫ x in (0:ℝ)..period, (scalarU f x : ℂ)*direction (f x) +
      (normalRate f x : ℂ)*(Complex.I*direction (f x))) / (period:ℂ)) = _
  have cu : Continuous (fun x => (scalarU f x : ℂ)*direction (f x)) :=
    (Complex.continuous_ofReal.comp u).mul t
  have cn : Continuous (fun x => (normalRate f x : ℂ)*(Complex.I*direction (f x))) :=
    (Complex.continuous_ofReal.comp n).mul (continuous_const.mul t)
  rw [intervalIntegral.integral_add (cu.intervalIntegrable ..) (cn.intervalIntegrable ..),
    normalRate_integral sm per,add_zero]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.logRate_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.scalarU_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.centerRate_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.scalarU_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.scalarU_periodic
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.scalarU_average
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.mean_velocity_eq_centerRate

