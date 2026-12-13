import Migration.ContinuationDissipation
import Migration.ContinuationControl
import Migration.ContinuationBendingBound
import Migration.ContinuationClosure

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {h : ℝ} {θ : ℝ → ℝ → ℝ} {r E : ℝ}

theorem PhasePath.bending_bound (p : PhasePath h θ) (hr : 0<r)
    (base : jetEn 1 (θ 0) ≤ E*r) {t : ℝ} (ht : t ∈ Icc 0 h) :
    jetEn 1 (θ t) ≤ E * radiusFromPhase r θ t := by
  have c : Continuous (fun u => jetEn 1 (θ u) / radiusFromPhase r θ u) :=
    (p.en_cont 1).div (p.r_cont r) (fun u => (metric_positive hr θ u).ne')
  apply (div_le_iff₀ (metric_positive hr θ t)).mp
  refine (nonincrease ht.1 c.continuousOn ?_).trans ?_
  · intro x hx
    refine ⟨_,?_,p.bending_rate hr (t:=x) ⟨hx.1,hx.2.trans_le ht.2⟩⟩
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg period_pos.le (fun _ _ => sq_nonneg _)))
      (metric_positive hr θ x).le
  · rw [metric_launch]
    exact (div_le_iff₀ hr).mpr base

theorem PhasePath.radius_upper (p : PhasePath h θ) (hr : 0<r)
    (base : jetEn 1 (θ 0) ≤ E*r) {t : ℝ} (ht : t ∈ Icc 0 h) :
    radiusFromPhase r θ t ≤ r + (E^3/period) * runTime r θ t := by
  let a := E^3/period
  have c : Continuous (fun u => radiusFromPhase r θ u - a*runTime r θ u) :=
    (p.r_cont r).sub ((p.clock_cont r).const_mul a)
  have h0 : radiusFromPhase r θ t - a*runTime r θ t ≤
      radiusFromPhase r θ 0 - a*runTime r θ 0 := by
    apply nonincrease ht.1 c.continuousOn
    intro x hx
    have e := p.bending_bound hr base (t:=x) ⟨hx.1.le,hx.2.le.trans ht.2⟩
    have b := average_stress_lower (p.smooth x) (p.periodic x) e
    refine ⟨_,?_,(p.r_rate r x).sub ((p.clock_rate r x).const_mul a)⟩
    have hmul := mul_le_mul_of_nonneg_left b (metric_positive hr θ x).le
    unfold a
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]
  rw [metric_launch,runTime_zero,mul_zero,sub_zero] at h0
  exact sub_le_iff_le_add.mp h0

theorem PhasePath.radius_lower (p : PhasePath h θ) (hr : 0<r)
    (ep : 0<E) (base : jetEn 1 (θ 0) ≤ E*r)
    (closed : (∫ x in (0:ℝ)..period, density (radiusFromPhase r θ) θ 0 x) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    1/(period*E) ≤ radiusFromPhase r θ t := by
  have lower := p.jet_floor r hr closed ht
  have upper := p.bending_bound hr base ht
  apply (div_le_iff₀ (mul_pos period_pos ep)).mpr
  linarith only [lower,mul_le_mul_of_nonneg_left upper period_pos.le]

/-- Lower and upper bounds use the physical time, even though the
equations being continued run on the native clock. -/
theorem PhasePath.clock_lower (p : PhasePath h θ) (hr : 0<r)
    (ep : 0<E) (base : jetEn 1 (θ 0) ≤ E*r)
    (closed : (∫ x in (0:ℝ)..period, density (radiusFromPhase r θ) θ 0 x) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    t * (1/(period*E))^4 ≤ runTime r θ t := by
  have pp := period_pos
  have a := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun _ => (1/(period*E))^4) (g:=fun u => radiusFromPhase r θ u ^ 4)
    ht.1 (intervalIntegrable_const) (((p.r_cont r).pow 4).intervalIntegrable ..)
    (fun x hx => pow_le_pow_left₀ (by positivity)
      (p.radius_lower hr ep base closed ⟨hx.1,hx.2.trans ht.2⟩) 4)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at a
  exact a

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.radius_upper
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.clock_lower
