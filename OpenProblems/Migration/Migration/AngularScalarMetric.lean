import Migration.AngularJointC1
import Migration.AngularPlaneEvolution

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes GeometricRate
set_option maxHeartbeats 120000

def radiusFromPhase (r₀ : ℝ) (θ : ℝ → ℝ → ℝ) (t : ℝ) :=
  r₀*Real.exp (-(∫ s in 0..t, average (stress (θ s))))

private theorem mean_continuous {f : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry f)) :
    Continuous (fun t => average (f t)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=f) c
    0 PhysicalModes.period).div_const _

private theorem radial_derivative (θ : ℝ → ℝ → ℝ) (r₀ : ℝ)
    (av : Continuous (fun t => average (stress (θ t)))) :
    ContDiff ℝ 1 (radiusFromPhase r₀ θ) ∧
    ∀ t, HasDerivAt (radiusFromPhase r₀ θ) (-radiusFromPhase r₀ θ t*average (stress (θ t))) t := by
  have d (t : ℝ) : HasDerivAt (radiusFromPhase r₀ θ) (-radiusFromPhase r₀ θ t*average (stress (θ t))) t := by
    apply ((av.integral_hasStrictDerivAt (a:=0) (b:=t)).hasDerivAt.neg.exp.const_mul r₀).congr_deriv
    unfold radiusFromPhase
    generalize average (stress (θ t)) = q
    generalize Real.exp _ = b
    ring
  have rc : Continuous (radiusFromPhase r₀ θ) := continuous_iff_continuousAt.mpr (fun t => (d t).continuousAt)
  have one : ContDiff ℝ 1 (radiusFromPhase r₀ θ) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (d t).differentiableAt,?_⟩
    rw [show deriv (radiusFromPhase r₀ θ) = _ from funext (fun t => (d t).deriv)]
    exact rc.neg.mul av
  exact ⟨one,d⟩

private theorem phase_velocity_cont (θ : ℝ → ℝ → ℝ)
    (c : Continuous (Function.uncurry θ))
    (v : Continuous (fun z : ℝ×ℝ => iteratedDeriv 1 (θ z.1) z.2))
    (w : Continuous (fun z : ℝ×ℝ => iteratedDeriv 2 (θ z.1) z.2))
    (u : Continuous (fun z : ℝ×ℝ => iteratedDeriv 3 (θ z.1) z.2))
    (st : Continuous (fun z : ℝ×ℝ => stress (θ z.1) z.2))
    (av : Continuous (fun t => average (stress (θ t)))) :
    Continuous (fun z : ℝ×ℝ => velocity (θ z.1) z.2) := by
  have p : Continuous (fun z : ℝ×ℝ => integralStress (θ z.1) z.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=fun t s => stress (θ t) s-average (stress (θ t))) (st.sub (av.comp continuous_fst))
  have ma := mean_continuous (f:=fun t => integralStress (θ t)) p
  have A : Continuous (fun z : ℝ×ℝ => tangentRate (θ z.1) z.2) := (p.sub (ma.comp continuous_fst)).sub (v.mul w)
  have B : Continuous (fun z : ℝ×ℝ => normalRate (θ z.1) z.2) := (u.add ((v.pow 3).div_const 2)).neg
  have T : Continuous (fun z : ℝ×ℝ => direction (θ z.1 z.2)) := by
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp c).mul continuous_const)
  exact (A.smul T).add (B.smul ((continuous_const (y:=Complex.I)).mul T))

private theorem at_anchor (F : ℝ → ℝ → ℂ) (c : Continuous (Function.uncurry F)) :
    Continuous (fun t => F t 0) :=
  c.comp (show Continuous (fun t : ℝ => (t,(0:ℝ))) from continuous_id.prodMk continuous_const)

theorem radial_quantities (θ : ℝ → ℝ → ℝ) (r₀ : ℝ)
    (c : Continuous (Function.uncurry θ))
    (v : Continuous (fun z : ℝ×ℝ => iteratedDeriv 1 (θ z.1) z.2))
    (w : Continuous (fun z : ℝ×ℝ => iteratedDeriv 2 (θ z.1) z.2))
    (u : Continuous (fun z : ℝ×ℝ => iteratedDeriv 3 (θ z.1) z.2)) :
    ContDiff ℝ 1 (radiusFromPhase r₀ θ) ∧
    (∀ t, HasDerivAt (radiusFromPhase r₀ θ) (-radiusFromPhase r₀ θ t*average (stress (θ t))) t) ∧
    Continuous (fun t => (radiusFromPhase r₀ θ t:ℂ)*velocity (θ t) 0) := by
  have st : Continuous (fun z : ℝ×ℝ => stress (θ z.1) z.2) := by
    unfold stress
    exact (w.pow 2).sub ((v.pow 4).div_const 2)
  have av := mean_continuous (f:=fun t => stress (θ t)) st
  obtain ⟨one,d⟩ := radial_derivative θ r₀ av
  have V := phase_velocity_cont θ c v w u st av
  have V0 := at_anchor (fun t => velocity (θ t)) V
  have rC : Continuous (fun t => (radiusFromPhase r₀ θ t:ℂ)) :=
    Complex.continuous_ofReal.comp one.continuous
  exact ⟨one,d,rC.mul V0⟩

theorem metric_launch (r₀ : ℝ) (θ : ℝ → ℝ → ℝ) : radiusFromPhase r₀ θ 0=r₀ := by simp [radiusFromPhase]

theorem metric_positive {r₀ : ℝ} (pos : 0<r₀) (θ : ℝ → ℝ → ℝ) (t : ℝ) :
    0<radiusFromPhase r₀ θ t := mul_pos pos (Real.exp_pos _)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.radial_quantities
