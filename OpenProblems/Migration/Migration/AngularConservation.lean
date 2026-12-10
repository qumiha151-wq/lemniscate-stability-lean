import Migration.AngularFlux

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow GeometricRate PhysicalModes

theorem continuous_stress {f : ℝ → ℝ} (sm : ContDiff ℝ 4 f) : Continuous (stress f) :=
  ((sm.continuous_iteratedDeriv (m:=2) (by decide)).pow 2).sub
    (((sm.continuous_iteratedDeriv (m:=1) (by decide)).pow 4).div_const 2)

private theorem continuous_rate {f : ℝ → ℝ} (sm : ContDiff ℝ 4 f) : Continuous (phaseRate f) := by
  have c := (continuous_stress sm).sub (continuous_const (y:=average (stress f)))
  have p : Continuous (integralStress f) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).continuousAt
  have u := sm.continuous_iteratedDeriv (m:=1) (by decide)
  have v := sm.continuous_iteratedDeriv (m:=2) (by decide)
  have w := sm.continuous_iteratedDeriv (m:=4) (by decide)
  exact (w.neg.sub (((u.pow 2).const_mul (5/2)).mul v)).add (u.mul (p.sub continuous_const))

private theorem at_period {f : ℝ → ℝ} (per : Function.Periodic f period) (k : ℕ) :
    iteratedDeriv k f period = iteratedDeriv k f 0 := by
  have h : Function.Periodic (iteratedDeriv k f) period := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using per
    | succ k ih =>
      rw [iteratedDeriv_succ]
      intro x
      rw [←deriv_comp_add_const]
      exact congrArg (fun g : ℝ → ℝ => deriv g x) (funext ih)
  simpa using h 0

theorem velocity_seam {f : ℝ → ℝ} (sm : ContDiff ℝ 4 f) (per : Function.Periodic f period) :
    velocity f period = velocity f 0 := by
  have p : integralStress f period = 0 := by
    rw [integralStress,intervalIntegral.integral_sub ((continuous_stress sm).intervalIntegrable ..)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,average]
    field_simp [period_pos.ne']
    ring
  have z : integralStress f 0 = 0 := by simp [integralStress]
  have fp : f period=f 0 := by simpa using per 0
  simp only [velocity,tangentRate,normalRate,p,z,at_period per,fp]

def density (r : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (t x : ℝ) : ℂ :=
  (r t:ℂ)*direction (θ t x)

def coordinatePrimitive (L : ℂ →L[ℝ] ℝ) (r : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ u in 0..x, L (density r θ t u)

/-- Integrating the scaled unit tangent along the spatial variable recovers the
velocity difference of its two endpoints on any smooth solution of the phase equation. -/
theorem primitive_time {J : Set ℝ} (o : IsOpen J) {r : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}
    (joint : ContDiffOn ℝ 1 (fun z : ℝ×ℝ => density r θ z.1 z.2) (J ×ˢ (univ : Set ℝ)))
    {t : ℝ} (ht : t ∈ J) (sm : ContDiff ℝ 4 (θ t))
    (dr : HasDerivAt r (-r t*average (stress (θ t))) t)
    (dt : ∀ x, HasDerivAt (fun s => θ s x) (phaseRate (θ t) x) t) (L : ℂ →L[ℝ] ℝ) (x : ℝ) :
    HasDerivAt (fun s => coordinatePrimitive L r θ s x)
      (L ((r t:ℂ)*velocity (θ t) x)-L ((r t:ℂ)*velocity (θ t) 0)) t := by
  let G := fun y => (-(average (stress (θ t)):ℂ)+(phaseRate (θ t) y:ℂ)*Complex.I)*direction (θ t y)
  have d (y : ℝ) : HasDerivAt (fun s => density r θ s y) ((r t:ℂ)*G y) t := by
    apply (dr.ofReal_comp.mul (direction_rate (dt y))).congr_deriv
    simp only [G,Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  have cs : Continuous (fun y => direction (θ t y)) := by unfold direction; fun_prop (disch:=exact sm.continuous)
  have cg : Continuous G :=
    (continuous_const.add (((Complex.continuous_ofReal.comp (continuous_rate sm)).mul continuous_const))).mul cs
  let V := fun y => L ((r t:ℂ)*velocity (θ t) y)
  have dv (y : ℝ) : HasDerivAt V (L ((r t:ℂ)*G y)) y :=
    L.hasFDerivAt.comp_hasDerivAt y ((velocity_spatial_derivative sm y).const_mul (r t:ℂ))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x) (fun y _ => dv y)
    ((L.continuous.comp (cg.const_mul (r t:ℂ))).intervalIntegrable ..)
  have h := hasDerivAt_intervalIntegral_of_jointC1 (a:=0) (b:=x) (F:=fun s y => L (density r θ s y))
    o (L.contDiff.comp_contDiffOn joint) ht
  apply h.congr_deriv
  calc _ = ∫ y in 0..x, L ((r t:ℂ)*G y) := by
         apply intervalIntegral.integral_congr
         intro y _
         exact (L.hasFDerivAt.comp_hasDerivAt t (d y)).deriv
       _ = _ := eq

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.primitive_time
