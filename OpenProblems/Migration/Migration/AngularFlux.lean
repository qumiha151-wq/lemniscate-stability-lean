import Migration.AngleVelocityRecovery

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open GeometricRate PhysicalModes

/-- Right hand side of the uniform-arclength phase equation in native time. -/
def phaseRate (f : ℝ → ℝ) (x : ℝ) :=
  -iteratedDeriv 4 f x - (5/2)*(iteratedDeriv 1 f x)^2*iteratedDeriv 2 f x +
    iteratedDeriv 1 f x * (integralStress f x-average (integralStress f))

private theorem jet {f : ℝ → ℝ} (smooth : ContDiff ℝ 4 f) (k : ℕ) (hk : k < 4) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (smooth.differentiable_iteratedDeriv k (by exact_mod_cast hk) x).hasDerivAt

private theorem d_integral {f : ℝ → ℝ} (smooth : ContDiff ℝ 4 f) (x : ℝ) :
    HasDerivAt (integralStress f) (stress f x-average (stress f)) x := by
  have c : Continuous (fun y => stress f y-average (stress f)) :=
    (((smooth.continuous_iteratedDeriv (m:=2) (by decide)).pow 2).sub
      (((smooth.continuous_iteratedDeriv (m:=1) (by decide)).pow 4).div_const 2)).sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem frame_rate_derivatives {f : ℝ → ℝ} (smooth : ContDiff ℝ 4 f) (x : ℝ) :
    HasDerivAt (tangentRate f) (-average (stress f)+normalRate f x*iteratedDeriv 1 f x) x ∧
    HasDerivAt (normalRate f) (phaseRate f x-tangentRate f x*iteratedDeriv 1 f x) x := by
  have u := jet smooth 1 (by decide) x
  have v := jet smooth 2 (by decide) x
  have w := jet smooth 3 (by decide) x
  constructor
  · apply (((d_integral smooth x).sub_const _).sub (u.mul v)).congr_deriv
    simp only [normalRate,stress]
    ring
  · apply (w.add ((u.pow 3).div_const 2)).neg.congr_deriv
    simp only [phaseRate,tangentRate]
    ring

theorem direction_rate {f : ℝ → ℝ} {d x : ℝ} (diff : HasDerivAt f d x) :
    HasDerivAt (fun s => direction (f s)) ((d:ℂ)*Complex.I*direction (f x)) x := by
  apply ((diff.ofReal_comp.mul_const Complex.I).cexp).congr_deriv
  unfold direction
  ring

/-- The derivative of the reconstructed velocity is the space-time flux of the
unit tangent. The identity uses only a smooth real angular slice. -/
theorem velocity_spatial_derivative {f : ℝ → ℝ} (smooth : ContDiff ℝ 4 f) (x : ℝ) :
    HasDerivAt (velocity f)
      ((-(average (stress f):ℂ)+(phaseRate f x:ℂ)*Complex.I)*direction (f x)) x := by
  obtain ⟨a,b⟩ := frame_rate_derivatives smooth x
  have fx : HasDerivAt f (iteratedDeriv 1 f x) x := by
    simpa only [iteratedDeriv_zero] using jet smooth 0 (by decide) x
  have T := direction_rate fx
  have v := (a.ofReal_comp.mul T).add (b.ofReal_comp.mul (T.const_mul Complex.I))
  change HasDerivAt (fun s => (tangentRate f s:ℂ)*direction (f s)+
    (normalRate f s:ℂ)*(Complex.I*direction (f s))) _ x
  apply v.congr_deriv
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg]
  linear_combination (normalRate f x:ℂ) * ((iteratedDeriv 1 f x : ℝ):ℂ) * direction (f x) * Complex.I_mul_I

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.velocity_spatial_derivative
