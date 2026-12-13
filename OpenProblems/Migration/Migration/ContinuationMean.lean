import Migration.ContinuationCanonical

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes GeometricRate
set_option maxHeartbeats 1000000

/-- Position at native time, including motion of the point with label zero. -/
def nativeX (b : ℂ) (r : ℝ) (θ : ℝ → ℝ → ℝ) :=
  positionFromPhase (movingBase b 0 (radiusFromPhase r θ) θ) (radiusFromPhase r θ) θ

/-- The spatial mean in the constant-speed parameter. -/
def meanX (X : ℝ → ℂ) : ℂ := (∫ x in (0:ℝ)..period, X x)/(period:ℂ)

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem PhasePath.velocity_cont (p : PhasePath h θ) :
    Continuous (fun z : ℝ × ℝ => velocity (θ z.1) z.2) := by
  have c : Continuous (fun z : ℝ × ℝ => integralStress (θ z.1) z.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=fun t s => stress (θ t) s-average (stress (θ t)))
      (p.stress_cont.sub (p.mean_cont.comp continuous_fst))
  have ac : Continuous (fun t => average (integralStress (θ t))) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun t x => integralStress (θ t) x) c 0 period).div_const _
  have tc : Continuous (fun z : ℝ × ℝ => tangentRate (θ z.1) z.2) :=
    (c.sub (ac.comp continuous_fst)).sub ((p.joint 1).mul (p.joint 2))
  have nc : Continuous (fun z : ℝ × ℝ => normalRate (θ z.1) z.2) :=
    ((p.joint 3).add (((p.joint 1).pow 3).div_const 2)).neg
  have dc : Continuous (fun z : ℝ × ℝ => direction (θ z.1 z.2)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp p.cont).mul continuous_const)
  exact (tc.smul dc).add (nc.smul ((continuous_const (y:=Complex.I)).mul dc))

private theorem PhasePath.base_deriv (p : PhasePath h θ) (b : ℂ) (r t : ℝ) :
    HasDerivAt (movingBase b 0 (radiusFromPhase r θ) θ)
      ((radiusFromPhase r θ t:ℂ)*velocity (θ t) 0) t := by
  have c := (radial_quantities θ r p.cont (p.joint 1) (p.joint 2) (p.joint 3)).2.2
  exact (c.integral_hasStrictDerivAt (a:=0) (b:=t)).hasDerivAt.const_add b

theorem PhasePath.nativeX_cont (p : PhasePath h θ) (b : ℂ) (r : ℝ) :
    Continuous (Function.uncurry (nativeX b r θ)) := by
  have cb : Continuous (movingBase b 0 (radiusFromPhase r θ) θ) :=
    continuous_iff_continuousAt.mpr fun t => (p.base_deriv b r t).continuousAt
  have cd : Continuous (fun z : ℝ × ℝ => density (radiusFromPhase r θ) θ z.1 z.2) :=
    (Complex.continuous_ofReal.comp ((p.r_cont r).comp continuous_fst)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp p.cont).mul (continuous_const (y:=Complex.I))))
  exact (cb.comp continuous_fst).add
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=density (radiusFromPhase r θ) θ) cd)

theorem PhasePath.meanX_cont (p : PhasePath h θ) (b : ℂ) (r : ℝ) :
    Continuous (fun t => meanX (nativeX b r θ t)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=nativeX b r θ) (p.nativeX_cont b r) 0 period).div_const _

theorem PhasePath.nativeX_rate (p : PhasePath h θ) (b : ℂ) (r : ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 h) (x : ℝ) :
    HasDerivAt (fun u => nativeX b r θ u x) ((radiusFromPhase r θ t:ℂ)*velocity (θ t) x) t :=
  position_time (p.native r) _ ht (p.base_deriv b r t) x

theorem PhasePath.meanX_rate (p : PhasePath h θ) (b : ℂ) {r : ℝ} (_hr : 0 < r)
    {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun u => meanX (nativeX b r θ u))
      ((radiusFromPhase r θ t:ℂ)*meanX (velocity (θ t))) t := by
  have cv := (Complex.continuous_ofReal.comp ((p.r_cont r).comp continuous_fst)).mul
    p.velocity_cont
  have q := integral_time (F:=nativeX b r θ)
    (D:=fun u x => (radiusFromPhase r θ u:ℂ)*velocity (θ u) x) isOpen_Ioo
    (p.nativeX_cont b r).continuousOn cv.continuousOn (fun u hu x _ => p.nativeX_rate b r hu x) ht
  rw [intervalIntegral.integral_const_mul] at q
  unfold meanX
  rw [←mul_div_assoc]
  exact q.div_const _

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.meanX_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.meanX_rate
