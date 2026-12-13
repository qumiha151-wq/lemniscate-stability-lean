import Migration.ContinuationData

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes

private def bendingFlux (f : ℝ → ℝ) (x : ℝ) :=
  -2 * iteratedDeriv 2 f x * normalRate f x - (iteratedDeriv 1 f x)^2 * tangentRate f x

private theorem bendingFlux_deriv {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (bendingFlux f) (-2 * (iteratedDeriv 2 f x * phaseRate f x) +
      average (stress f) * (iteratedDeriv 1 f x)^2 + 2 * (normalRate f x)^2) x := by
  obtain ⟨dT, dN⟩ := frame_rate_derivatives (sm.of_le (by decide)) x
  apply ((((diff_jet sm 2 x).const_mul (-2 : ℝ)).mul dN).sub
    (((diff_jet sm 1 x).pow 2).mul dT)).congr_deriv
  simp only [normalRate, Nat.reduceAdd, Pi.pow_apply]
  ring

private theorem bendingFlux_edge {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) : bendingFlux f period = bendingFlux f 0 := by
  have c : Continuous (stress f) := continuous_stress (sm.of_le (by decide))
  have h : integralStress f period = integralStress f 0 := by
    unfold integralStress
    rw [intervalIntegral.integral_same,
      intervalIntegral.integral_sub (c.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, average]
    field_simp [period_pos.ne']
    ring
  simp only [bendingFlux, normalRate, tangentRate, h, jet_edge per]

/-- The spatial energy law for a periodic angle in the normalized gauge. -/
theorem phase_bending_identity {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) :
    -2 * (∫ x in (0:ℝ)..period, iteratedDeriv 2 f x * phaseRate f x) +
      average (stress f) * jetEn 1 f = -2 * (∫ x in (0:ℝ)..period, (normalRate f x)^2) := by
  have cp : Continuous (phaseRate f) := by
    simp_rw [show phaseRate f = fun x => -iteratedDeriv 4 f x + phaseNonlin f x from
      funext (phaseRate_split f)]
    exact (smooth_jet sm 4).neg.add (phaseNonlin_cont sm)
  have c₁ : Continuous (fun x => -2 * (iteratedDeriv 2 f x * phaseRate f x)) :=
    ((smooth_jet sm 2).mul cp).const_mul (-2 : ℝ)
  have c₂ : Continuous (fun x => average (stress f) * (iteratedDeriv 1 f x)^2) :=
    ((smooth_jet sm 1).pow 2).const_mul (average (stress f))
  have cn : Continuous (normalRate f) :=
    ((smooth_jet sm 3).add (((smooth_jet sm 1).pow 3).div_const 2)).neg
  have c₃ : Continuous (fun x => 2 * (normalRate f x)^2) := (cn.pow 2).const_mul (2 : ℝ)
  have c₁₂ : Continuous (fun x => -2 * (iteratedDeriv 2 f x * phaseRate f x) +
      average (stress f) * (iteratedDeriv 1 f x)^2) := c₁.add c₂
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := period)
    (fun x _ => bendingFlux_deriv sm x) (((c₁.add c₂).add c₃).intervalIntegrable ..)
  rw [bendingFlux_edge sm per, sub_self,
    intervalIntegral.integral_add (c₁₂.intervalIntegrable ..) (c₃.intervalIntegrable ..),
    intervalIntegral.integral_add (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at eq
  unfold jetEn
  linarith only [eq]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.phase_bending_identity
