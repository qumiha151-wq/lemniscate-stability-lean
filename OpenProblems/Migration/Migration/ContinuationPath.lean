import Migration.ContinuationData

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000


/-- A fixed period evolution in the natural clock. The extension outside
the closed time interval is used only to state continuity of spatial jets. -/
structure PhasePath (h : ℝ) (θ : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t, ContDiff ℝ ∞ (θ t)
  periodic : ∀ t, Function.Periodic (θ t) period
  joint : ∀ j, Continuous (fun z : ℝ×ℝ => iteratedDeriv j (θ z.1) z.2)
  rate : ∀ t ∈ Ioo 0 h, ∀ x, HasDerivAt (fun r => θ r x) (phaseRate (θ t) x) t

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem PhasePath.cont (p : PhasePath h θ) : Continuous (Function.uncurry θ) := by
  change Continuous (fun z : ℝ×ℝ => θ z.1 z.2)
  simpa only [iteratedDeriv_zero] using p.joint 0

theorem PhasePath.en_cont (p : PhasePath h θ) (j : ℕ) :
    Continuous (fun t => jetEn j (θ t)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun t x => (iteratedDeriv j (θ t) x)^2) (by
      change Continuous (fun z : ℝ×ℝ => (iteratedDeriv j (θ z.1) z.2)^2)
      exact (p.joint j).pow 2) 0 period

theorem PhasePath.r_cont (p : PhasePath h θ) (r : ℝ) :
    Continuous (radiusFromPhase r θ) :=
  (radial_quantities θ r p.cont (p.joint 1) (p.joint 2) (p.joint 3)).1.continuous

theorem PhasePath.r_rate (p : PhasePath h θ) (r t : ℝ) :
    HasDerivAt (radiusFromPhase r θ)
      (-radiusFromPhase r θ t * average (stress (θ t))) t :=
  (radial_quantities θ r p.cont (p.joint 1) (p.joint 2) (p.joint 3)).2.1 t

theorem PhasePath.stress_cont (p : PhasePath h θ) :
    Continuous (fun z : ℝ × ℝ => stress (θ z.1) z.2) :=
  ((p.joint 2).pow 2).sub (((p.joint 1).pow 4).div_const 2)

theorem PhasePath.mean_cont (p : PhasePath h θ) :
    Continuous (fun t => average (stress (θ t))) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun t x => stress (θ t) x) p.stress_cont 0 period).div_const _

theorem PhasePath.nonlin_cont (p : PhasePath h θ) :
    Continuous (fun z : ℝ × ℝ => phaseNonlin (θ z.1) z.2) := by
  have c : Continuous (fun z : ℝ×ℝ => integralStress (θ z.1) z.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=fun t s => stress (θ t) s-average (stress (θ t)))
      (p.stress_cont.sub (p.mean_cont.comp continuous_fst))
  have a : Continuous (fun t => average (integralStress (θ t))) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun t x => integralStress (θ t) x) c 0 period).div_const _
  exact ((continuous_const.mul ((p.joint 1).pow 2)).mul (p.joint 2)).add
    ((p.joint 1).mul (c.sub (a.comp continuous_fst)))

theorem PhasePath.rhs_cont (p : PhasePath h θ) :
    Continuous (fun z : ℝ × ℝ => phaseRate (θ z.1) z.2) := by
  simp_rw [phaseRate_split]
  exact (p.joint 4).neg.add p.nonlin_cont

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.rhs_cont
