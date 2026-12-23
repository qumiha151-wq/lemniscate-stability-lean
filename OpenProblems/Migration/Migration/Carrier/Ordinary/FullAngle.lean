import Migration.Carrier.Ordinary.LiftedLaunch
import Migration.ContinuationExtend

/-! # Winding, angular energies and the physical clock -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

def raised (m : ℝ) (θ : ℝ → ℝ → ℝ) (t : ℝ) := angle m (θ t)

theorem angle_high (m : ℝ) (c : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv (j+2) (angle m f) = iteratedDeriv (j+2) f := by
  induction j with
  | zero => exact angle_dd m (c.differentiable (by simp))
  | succ j ih => rw [iteratedDeriv_succ,ih,← iteratedDeriv_succ]

theorem higher_energy (m : ℝ) (c : ContDiff ℝ ∞ f) (j : ℕ) :
    jetEn (j+2) (angle m f) = jetEn (j+2) f := by
  simp only [jetEn,angle_high m c j]

theorem jet_cycle (m : ℝ) (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) (j : ℕ) :
    Function.Periodic (iteratedDeriv (j+1) (angle m f)) period := by
  cases j with
  | zero =>
    rw [iteratedDeriv_one,angle_d m (c.differentiable (by simp))]
    have d : Function.Periodic (deriv f) period := by simpa using periodic_jet p 1
    exact fun x => congrArg (· + m) (d x)
  | succ j =>
    rw [angle_high m c j]
    exact periodic_jet p _

theorem zero_slope (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) :
    (∫ u in (0:ℝ)..period, deriv f u) = 0 := by
  have d := (contDiff_infty_iff_deriv.mp c).2.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (c.differentiable (by simp) x).hasDerivAt) (d.intervalIntegrable ..),
    show f period = f 0 by simpa using p 0,sub_self]

/-- In the unnormalized energy there is a fixed contribution from winding.
Only the periodic part varies. -/
theorem angle_energy (m : ℝ) (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) :
    jetEn 1 (angle m f) = jetEn 1 f + period * m^2 := by
  have d := (contDiff_infty_iff_deriv.mp c).2.continuous
  have q : Continuous (fun x => (deriv f x)^2) := d.pow 2
  have w : Continuous (fun x => (2*m)*deriv f x) := continuous_const.mul d
  have a : Continuous (fun x => (deriv f x)^2 + 2*m*deriv f x) := q.add w
  simp only [jetEn,iteratedDeriv_one,angle_d m (c.differentiable (by simp))]
  simp_rw [show ∀ x : ℝ, (x+m)^2 = x^2 + 2*m*x + m^2 by intro x; ring]
  rw [intervalIntegral.integral_add (a.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_add (q.intervalIntegrable ..) (w.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,zero_slope c p,mul_zero,add_zero,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem rest_le (m : ℝ) (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) :
    jetEn 1 f ≤ jetEn 1 (angle m f) := by
  rw [angle_energy m c p]
  exact le_add_of_nonneg_right (mul_nonneg PhysicalModes.period_pos.le (sq_nonneg _))

theorem slope_floor (m : ℝ) (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) :
    m^2 ≤ jetEn 1 (angle m f) := by
  rw [angle_energy m c p]
  have a : 1 ≤ period := by unfold period; linarith [Real.pi_gt_three]
  exact le_add_of_nonneg_of_le (jetEn_nonneg ..) (le_mul_of_one_le_left (sq_nonneg _) a)

theorem floor_one (w : 1 ≤ |m|) (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) :
    1 ≤ jetEn 1 (angle m f) := by
  apply le_trans _ (slope_floor m c p)
  rw [← sq_abs]
  exact one_le_pow₀ w

end

/-! ## Continuous full-angle rates and the physical clock -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

theorem Pathway.cont (p : Pathway h m θ) : Continuous (Function.uncurry θ) := by
  change Continuous (fun z : ℝ×ℝ => θ z.1 z.2)
  simpa only [iteratedDeriv_zero] using p.joint 0

theorem Pathway.en_cont (p : Pathway h m θ) (j : ℕ) :
    Continuous (fun t => jetEn j (θ t)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun t x => (iteratedDeriv j (θ t) x)^2) (by
      change Continuous (fun z : ℝ×ℝ => (iteratedDeriv j (θ z.1) z.2)^2)
      exact (p.joint j).pow 2) 0 period

theorem Pathway.angular (p : Pathway h m θ) (t : ℝ) : ContDiff ℝ ∞ (raised m θ t) :=
  smooth_angle m (p.smooth t)

theorem Pathway.lift_cont (p : Pathway h m θ) : Continuous (Function.uncurry (raised m θ)) :=
  p.cont.add (continuous_const.mul continuous_snd)

theorem Pathway.jets (p : Pathway h m θ) (j : ℕ) :
    Continuous (fun z : ℝ × ℝ => iteratedDeriv j (raised m θ z.1) z.2) := by
  rcases j with _|(_|j)
  · simp only [iteratedDeriv_zero]
    exact p.lift_cont
  · have c : Continuous (fun z : ℝ × ℝ => deriv (θ z.1) z.2) := by
      simpa only [iteratedDeriv_one] using p.joint 1
    change Continuous (fun z : ℝ × ℝ => iteratedDeriv 1 (angle m (θ z.1)) z.2)
    simp_rw [iteratedDeriv_one,show ∀ t, deriv (angle m (θ t)) = fun x => deriv (θ t) x + m from
      fun t => angle_d m ((p.smooth t).differentiable (by simp))]
    exact c.add continuous_const
  simp only [raised,angle_high m (p.smooth _) j]
  exact p.joint (j+2)

theorem Pathway.lift_rate (p : Pathway h m θ) (i : t ∈ Ioo 0 h) (x : ℝ) :
    HasDerivAt (fun s => raised m θ s x) (AngleRecovery.phaseRate (raised m θ t) x) t :=
  (p.rate t i x).add_const (m*x)

theorem Pathway.r_cont (p : Pathway h m θ) (r : ℝ) :
    Continuous (radiusFromPhase r (raised m θ)) :=
  (radial_quantities (raised m θ) r p.lift_cont (p.jets 1) (p.jets 2) (p.jets 3)).1.continuous

theorem Pathway.r_rate (p : Pathway h m θ) (r t : ℝ) :
    HasDerivAt (radiusFromPhase r (raised m θ))
      (-radiusFromPhase r (raised m θ) t * AngleRecovery.average (AngleRecovery.stress (raised m θ t))) t :=
  (radial_quantities (raised m θ) r p.lift_cont (p.jets 1) (p.jets 2) (p.jets 3)).2.1 t

theorem Pathway.stress_cont (p : Pathway h m θ) :
    Continuous (fun z : ℝ × ℝ => AngleRecovery.stress (raised m θ z.1) z.2) :=
  ((p.jets 2).pow 2).sub (((p.jets 1).pow 4).div_const 2)

theorem Pathway.mean_cont (p : Pathway h m θ) :
    Continuous (fun t => AngleRecovery.average (AngleRecovery.stress (raised m θ t))) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun t x => AngleRecovery.stress (raised m θ t) x) p.stress_cont 0 period).div_const _

theorem Pathway.nonlin_cont (p : Pathway h m θ) :
    Continuous (fun z : ℝ × ℝ => phaseNonlin (raised m θ z.1) z.2) := by
  have c : Continuous (fun z : ℝ×ℝ => integralStress (raised m θ z.1) z.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=fun t s => AngleRecovery.stress (raised m θ t) s-AngleRecovery.average (AngleRecovery.stress (raised m θ t)))
      (p.stress_cont.sub (p.mean_cont.comp continuous_fst))
  have a : Continuous (fun t => AngleRecovery.average (integralStress (raised m θ t))) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun t x => integralStress (raised m θ t) x) c 0 period).div_const _
  exact ((continuous_const.mul ((p.jets 1).pow 2)).mul (p.jets 2)).add
    ((p.jets 1).mul (c.sub (a.comp continuous_fst)))

theorem Pathway.rhs_cont (p : Pathway h m θ) :
    Continuous (fun z : ℝ × ℝ => AngleRecovery.phaseRate (raised m θ z.1) z.2) := by
  simp_rw [phaseRate_split]
  exact (p.jets 4).neg.add p.nonlin_cont

theorem Pathway.clock_rate (p : Pathway h m θ) (r t : ℝ) :
    HasDerivAt (runTime r (raised m θ)) (radiusFromPhase r (raised m θ) t ^ 4) t :=
  (((p.r_cont r).pow 4).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem Pathway.clock_cont (p : Pathway h m θ) (r : ℝ) : Continuous (runTime r (raised m θ)) :=
  continuous_iff_continuousAt.mpr (fun t => (p.clock_rate r t).continuousAt)

theorem Pathway.clock_mono (p : Pathway h m θ) (r : ℝ) : Monotone (runTime r (raised m θ)) := by
  apply monotone_of_deriv_nonneg (fun t => (p.clock_rate r t).differentiableAt)
  intro x
  rw [(p.clock_rate r x).deriv]
  positivity

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.angle_energy
#print axioms MigrationGeometry.Carrier.Ordinary.floor_one
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.jets
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.rhs_cont
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.clock_mono
