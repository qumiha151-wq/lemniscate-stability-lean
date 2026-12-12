import PenalizedMigration
import LengthGrowth.ActualFlow.AbsoluteCurvatureCS

/-! Dissipation and the range of the native clock, without a parametrization
hypothesis beyond the original position equation. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false

variable {Z : ForwardImmersion} {μ t : ℝ}

def energyWith (Z : ForwardImmersion) (μ t : ℝ) := Z.energy t + μ * Z.length t
def speedNormal (Z : ForwardImmersion) (μ t u : ℝ) :=
  -force (Z.position t) u + μ * curvature (Z.position t) u

theorem inner_eq (h : IsPenalized Z μ) (ht : 0 < t) (u : ℝ) :
    inner ℝ (normal (Z.position t) u) (Z.interior.velocity t u) = speedNormal Z μ t u := by
  have hv : Z.interior.velocity t u = speedNormal Z μ t u • normal (Z.position t) u := by
    rw [Complex.real_smul]
    exact (Z.interior.position_time_hasDerivAt ht u).unique (h t ht u)
  rw [hv,real_inner_smul_right,real_inner_self_eq_norm_sq, normal_unit (Z.immersion t ht.le)]
  ring

theorem algebra (P : ℝ) {g f k a : ℝ → ℝ}
    (cg : Continuous g) (cf : Continuous f) (ck : Continuous k)
    (ca : Continuous a) (ha : ∀ x, a x = -f x + μ * k x) :
    (∫ u in 0..P, g u * f u * a u) + μ * (-(∫ u in 0..P, g u * k u * a u)) =
      -(∫ u in 0..P, g u * a u^2) := by
  rw [mul_neg,← sub_eq_add_neg,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (f := fun u => g u * f u * a u)
      (g := fun u => μ * (g u * k u * a u)) (((cg.mul cf).mul ca).intervalIntegrable ..)
      ((continuous_const.mul ((cg.mul ck).mul ca)).intervalIntegrable ..),
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [ha u]
  ring

theorem bend_rate (h : IsPenalized Z μ) (ht : 0 < t) :
    HasDerivAt Z.energy (∫ u in 0..Z.period, speed (Z.position t) u *
      force (Z.position t) u * speedNormal Z μ t u) t := by
  apply (Z.interior.energy_hasDerivAt_firstVariation ht).congr_deriv
  apply intervalIntegral.integral_congr
  intro u _
  exact congrArg ((speed (Z.position t) u * force (Z.position t) u) * ·) (inner_eq h ht u)

theorem len_rate (h : IsPenalized Z μ) (ht : 0 < t) :
    HasDerivAt Z.length (-(∫ u in 0..Z.period, speed (Z.position t) u *
      curvature (Z.position t) u * speedNormal Z μ t u)) t := by
  apply (Z.interior.length_hasDerivAt_firstVariation ht).congr_deriv
  apply congrArg Neg.neg
  apply intervalIntegral.integral_congr
  intro u _
  exact congrArg ((speed (Z.position t) u * curvature (Z.position t) u) * ·)
    ((real_inner_comm (normal (Z.position t) u) (Z.interior.velocity t u)).trans (inner_eq h ht u))

theorem rate_algebra (P μ : ℝ) {g f k : ℝ → ℝ}
    (cg : Continuous g) (cf : Continuous f) (ck : Continuous k) :
    (∫ u in 0..P, g u * f u * (-f u + μ * k u)) +
    μ * (-(∫ u in 0..P, g u * k u * (-f u + μ * k u))) =
      -(∫ u in 0..P, g u * (-f u + μ * k u)^2) :=
  algebra (μ := μ) (a := fun u => -f u + μ*k u) P cg cf ck
    (cf.neg.add (continuous_const.mul ck)) (fun _ => rfl)

theorem continuous_section {F : ℝ × ℝ → ℝ}
    (hc : ContinuousOn F (Ici (0:ℝ) ×ˢ univ)) (ht : 0 ≤ t) :
    Continuous (fun u => F (t,u)) :=
  hc.comp_continuous (f := fun u => (t,u))
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)

theorem dissipation (h : IsPenalized Z μ) (ht : 0 < t) :
    HasDerivAt (energyWith Z μ)
      (-(∫ u in 0..Z.period, speed (Z.position t) u * (speedNormal Z μ t u)^2)) t := by
  apply ((bend_rate h ht).add ((len_rate h ht).const_mul μ)).congr_deriv
  exact rate_algebra Z.period μ (g := speed (Z.position t)) (k := curvature (Z.position t))
    (f := force (Z.position t)) (continuous_section Z.speed_continuousOn ht.le)
    (continuous_section Z.force_continuousOn ht.le)
    (continuous_section Z.curvature_continuousOn ht.le)

theorem energy_decreases (h : IsPenalized Z μ) :
    AntitoneOn (energyWith Z μ) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (f := energyWith Z μ) (convex_Ici _)
    (Z.energy_continuousOn.add (continuousOn_const.mul Z.length_continuousOn))
  · rw [interior_Ici]
    exact fun s hs => (dissipation h hs).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs
    rw [(dissipation h hs).deriv]
    apply neg_nonpos.mpr
    exact intervalIntegral.integral_nonneg Z.period_pos.le
      (fun u _ => mul_nonneg (speed_pos (Z.immersion s (le_of_lt hs)) u).le (sq_nonneg _))

theorem length_bound (h : IsPenalized Z μ) (hμ : 0 < μ) (ht : 0 ≤ t) :
    Z.length t ≤ energyWith Z μ 0 / μ := by
  apply (le_div_iff₀ hμ).mpr
  refine le_trans ?_ (energy_decreases h (show (0:ℝ) ∈ Ici 0 from self_mem_Ici) ht ht)
  unfold energyWith
  linarith [Z.energy_nonneg t]

def clock (Z : ForwardImmersion) (t : ℝ) := ∫ s in (0:ℝ)..t, 1 / Z.length s ^ 4

theorem clock_reaches (h : IsPenalized Z μ) (hμ : 0 < μ) {T : ℝ} (hT : 0 < T) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T * (energyWith Z μ 0 / μ)^4 ∧ clock Z t = T := by
  let A := energyWith Z μ 0 / μ
  have hp : 0 < A := (Z.length_pos (t := 0) le_rfl).trans_le (length_bound h hμ le_rfl)
  let b := T * A^4
  have hb : (0:ℝ) ≤ b := by unfold b; positivity
  have hc : ContinuousOn (fun s => 1 / Z.length s ^ 4) (Icc (0:ℝ) b) :=
    continuousOn_const.div ((Z.length_continuousOn.mono
      (show Icc (0:ℝ) b ⊆ Ici 0 from fun _ h' => h'.1)).pow 4)
      (fun _ hs => pow_ne_zero _ (Z.length_pos hs.1).ne')
  have hu : ContinuousOn (clock Z) (Icc (0:ℝ) b) := by
    rw [← uIcc_of_le hb] at hc ⊢
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (hc.integrableOn_compact isCompact_uIcc)
  have hlo : T ≤ clock Z b := by
    have hi : (∫ _ in (0:ℝ)..b, 1 / A^4) ≤ clock Z b := by
      apply intervalIntegral.integral_mono_on hb (continuous_const.intervalIntegrable ..)
        (hc.intervalIntegrable_of_Icc hb)
      intro s hs
      exact one_div_le_one_div_of_le (pow_pos (Z.length_pos hs.1) _)
        (pow_le_pow_left₀ (Z.length_nonneg s) (length_bound h hμ hs.1) 4)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi
    have he : b * (1/A^4) = T := by unfold b; field_simp
    rwa [he] at hi
  have hz : clock Z 0 = 0 := by simp [clock]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hb hu
    (show T ∈ Icc (clock Z 0) (clock Z b) from ⟨hz.le.trans hT.le,hlo⟩)
  exact ⟨s,lt_of_le_of_ne hs.1 (by intro eq; rw [← eq,hz] at he; exact hT.ne he),hs.2,he⟩

end PenalizedMigration.AngleEnergy
