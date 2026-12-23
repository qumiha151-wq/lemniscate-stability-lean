import Migration.Carrier.Ordinary.AngularDissipation

/-! # Length and time bounds from the winding contribution -/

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


theorem rest_and_slope (m : ℝ) (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) :
    jetEn 1 f + m^2 ≤ jetEn 1 (angle m f) := by
  rw [angle_energy m c p]
  have a : 1 ≤ period := by unfold period; linarith [Real.pi_gt_three]
  exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) a)

/-- The constant slope is already paid for by the full energy. -/
theorem slope_young (m : ℝ) (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period)
    (hx : x ∈ Icc 0 period) {a : ℝ} (ha : 1 ≤ a) :
    a * ((iteratedDeriv 1 (angle m f) x)^2 / 2) ≤
      a^2 * jetEn 1 (angle m f) + jetEn 2 (angle m f) := by
  have y := first_jet_young c p x hx a (zero_le_one.trans ha)
  have e : jetEn 2 (angle m f) = jetEn 2 f := higher_energy m c 0
  rw [e,iteratedDeriv_one,angle_d m (c.differentiable (by simp))]
  rw [iteratedDeriv_one] at y
  have b : a ≤ a^2 := le_self_pow₀ ha (by decide)
  nlinarith only [y,mul_le_mul_of_nonneg_left (rest_and_slope m c p) (sq_nonneg a),
    mul_le_mul_of_nonneg_right b (sq_nonneg m),
    mul_nonneg (zero_le_one.trans ha) (sq_nonneg (deriv f x - m))]

theorem slope_fourth_integral (w : 1 ≤ |m|) (c : ContDiff ℝ ∞ f)
    (p : Function.Periodic f period) :
    (∫ x in (0:ℝ)..period, (iteratedDeriv 1 (angle m f) x)^4 / 2) ≤
      (jetEn 1 (angle m f))^3 + jetEn 2 (angle m f) := by
  let L := jetEn 1 (angle m f)
  let A := L^3 + jetEn 2 (angle m f)
  have b : 1 ≤ L := floor_one w c p
  have h : 0 < L := zero_lt_one.trans_le b
  let v := iteratedDeriv 1 (angle m f)
  have cp : Continuous v := smooth_jet (smooth_angle m c) 1
  have pt (x : ℝ) (hx : x ∈ Icc 0 period) :
      (v x)^4 / 2 ≤ (A/L) * (v x)^2 := by
    have e : (v x)^2 / 2 ≤ A/L := by
      apply (le_div_iff₀ h).mpr
      have i := slope_young m c p hx b
      change L * ((v x)^2 / 2) ≤ L^2 * L + _ at i
      unfold A
      linarith only [i]
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (v x))]
  have u : Continuous (fun x => (v x)^4 / 2) := (cp.pow 4).div_const _
  have d : Continuous (fun x => A/L * (v x)^2) := (cp.pow 2).const_mul _
  have z := intervalIntegral.integral_mono_on (μ:=volume) PhysicalModes.period_pos.le
    (u.intervalIntegrable ..) (d.intervalIntegrable ..) pt
  rw [intervalIntegral.integral_const_mul] at z
  change _ ≤ A/L * L at z
  rw [div_mul_cancel₀ _ h.ne'] at z
  exact z

theorem stress_lower (w : 1 ≤ |m|) (c : ContDiff ℝ ∞ f)
    (p : Function.Periodic f period) (hb : jetEn 1 (angle m f) ≤ B) :
    -B^3 / period ≤ AngleRecovery.average (AngleRecovery.stress (angle m f)) := by
  have s := smooth_angle m c
  have a : Continuous (fun x => (iteratedDeriv 2 (angle m f) x)^2) := (smooth_jet s 2).pow 2
  have d : Continuous (fun x => (iteratedDeriv 1 (angle m f) x)^4 / 2) :=
    ((smooth_jet s 1).pow 4).div_const 2
  have b := pow_le_pow_left₀ (jetEn_nonneg _ _) hb 3
  have z := slope_fourth_integral w c p
  unfold AngleRecovery.average AngleRecovery.stress
  apply div_le_div_of_nonneg_right _ PhysicalModes.period_pos.le
  rw [intervalIntegral.integral_sub (a.intervalIntegrable ..) (d.intervalIntegrable ..)]
  unfold jetEn at z b
  linarith only [z,b]

end

/-! ## Length and physical time controlled by winding alone -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


theorem Pathway.radius_upper (p : Pathway h m θ) (w : 1 ≤ |m|) (hr : 0<r)
    (base : jetEn 1 (raised m θ 0) ≤ E*r) {t : ℝ} (ht : t ∈ Icc 0 h) :
    radiusFromPhase r (raised m θ) t ≤ r + (E^3/period) * runTime r (raised m θ) t := by
  let a := E^3/period
  have c : Continuous (fun u => radiusFromPhase r (raised m θ) u - a*runTime r (raised m θ) u) :=
    (p.r_cont r).sub ((p.clock_cont r).const_mul a)
  have h0 : radiusFromPhase r (raised m θ) t - a*runTime r (raised m θ) t ≤
      radiusFromPhase r (raised m θ) 0 - a*runTime r (raised m θ) 0 := by
    apply nonincrease ht.1 c.continuousOn
    intro x hx
    have e := p.bending_bound hr base (t:=x) ⟨hx.1.le,hx.2.le.trans ht.2⟩
    have b := stress_lower w (p.smooth x) (p.periodic x) e
    refine ⟨_,?_,(p.r_rate r x).sub ((p.clock_rate r x).const_mul a)⟩
    have hmul := mul_le_mul_of_nonneg_left b (metric_positive hr (raised m θ) x).le
    unfold a
    simp only [div_eq_mul_inv,raised] at hmul ⊢
    linarith only [hmul]
  rw [metric_launch,runTime_zero,mul_zero,sub_zero] at h0
  exact sub_le_iff_le_add.mp h0

theorem Pathway.radius_lower (p : Pathway h m θ) (w : 1 ≤ |m|) (hr : 0<r)
    (ep : 0<E) (base : jetEn 1 (raised m θ 0) ≤ E*r)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    1/E ≤ radiusFromPhase r (raised m θ) t := by
  have lower := floor_one w (p.smooth t) (p.periodic t)
  have upper := p.bending_bound hr base ht
  apply (div_le_iff₀ ep).mpr
  rw [mul_comm]
  exact lower.trans upper

/-- Lower and upper bounds use the physical time, even though the
equations being continued run on the native clock. -/
theorem Pathway.clock_lower (p : Pathway h m θ) (w : 1 ≤ |m|) (hr : 0<r)
    (ep : 0<E) (base : jetEn 1 (raised m θ 0) ≤ E*r)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    t * (1/E)^4 ≤ runTime r (raised m θ) t := by
  have a := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun _ => (1/E)^4) (g:=fun u => radiusFromPhase r (raised m θ) u ^ 4)
    ht.1 (intervalIntegrable_const) (((p.r_cont r).pow 4).intervalIntegrable ..)
    (fun x hx => pow_le_pow_left₀ (by positivity)
      (p.radius_lower w hr ep base ⟨hx.1,hx.2.trans ht.2⟩) 4)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at a
  exact a

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.slope_young
#print axioms MigrationGeometry.Carrier.Ordinary.stress_lower
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.radius_upper
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.clock_lower
