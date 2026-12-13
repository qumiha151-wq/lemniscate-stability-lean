import Migration.ContinuationDiffBase
import Migration.ContinuationStressDiff

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


private theorem integral_bound {B D₁ D₂ a b : ℝ} (hb : 1 ≤ B)
    (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂) (ha : a ≤ B) (hc : b ≤ B) :
    25*B^2*D₂ + 100*B*(D₁+D₂)*b + 1024*B^6*D₁ + 16384*B^4*(D₁+D₂)*a ≤
      phaseBudget B * (D₁+D₂) := by
  have bp : 0<B := zero_lt_one.trans_le hb
  have p := mul_le_mul_of_nonneg_left hc (show 0 ≤ 100*B*(D₁+D₂) by positivity)
  have q := mul_le_mul_of_nonneg_left ha (show 0 ≤ 16384*B^4*(D₁+D₂) by positivity)
  unfold phaseBudget
  linarith only [p,q,mul_nonneg (sq_nonneg B) h₁,mul_nonneg (pow_nonneg bp.le 6) h₂]

private theorem first_bound {B : ℝ} {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f period) (hf : jetEn 1 f + jetEn 2 f ≤ B)
    (x : ℝ) (hx : x∈Icc 0 period) : (iteratedDeriv 1 f x)^2 ≤ B := by
  apply le_trans _ hf
  simpa only [one_pow,one_mul] using first_jet_young sf pf x hx 1 zero_le_one

theorem nonlinear_difference {B : ℝ} (hb : 1 ≤ B) {f g : ℝ → ℝ}
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period)
    (hf : jetEn 1 f + jetEn 2 f ≤ B) (hg : jetEn 1 g + jetEn 2 g ≤ B) :
    (∫ x in (0:ℝ)..period, (phaseNonlin f x - phaseNonlin g x)^2) ≤
      phaseBudget B * (jetEn 1 (f-g) + jetEn 2 (f-g)) := by
  let D := jetEn 1 (f-g) + jetEn 2 (f-g)
  have su := sf.sub sg
  have pu : Function.Periodic (f-g) period := fun x => by simp only [Pi.sub_apply,pf x,pg x]
  have bp := zero_le_one.trans hb
  have f₁ : jetEn 1 f ≤ B := by linarith only [hf,jetEn_nonneg 2 f]
  have f₂ : jetEn 2 f ≤ B := by linarith only [hf,jetEn_nonneg 1 f]
  have g₁ : jetEn 1 g ≤ B := by linarith only [hg,jetEn_nonneg 2 g]
  have g₂ : jetEn 2 g ≤ B := by linarith only [hg,jetEn_nonneg 1 g]
  have point (x : ℝ) (hx : x∈Icc 0 period) :
      (phaseNonlin f x - phaseNonlin g x)^2 ≤
      25*B^2*(iteratedDeriv 2 (f-g) x)^2 + 100*B*D*(iteratedDeriv 2 g x)^2 +
      1024*B^6*(iteratedDeriv 1 (f-g) x)^2 + 16384*B^4*D*(iteratedDeriv 1 g x)^2 := by
    have hp : |integralStress f x - average (integralStress f)| ≤ 16*B^3 := by
      apply (centered_stress_bound sf pf hb f₁ x hx).trans
      linarith only [mul_le_mul_of_nonneg_left (add_le_add hb f₂) (sq_nonneg B)]
    have hd : (iteratedDeriv 1 (f-g) x)^2 ≤ D := first_bound su pu le_rfl x hx
    rw [subtract_jet sf sg] at hd
    rw [subtract_jet sf sg,subtract_jet sf sg]
    exact forcing_diff_point bp (first_bound sf pf hf x hx)
      (first_bound sg pg hg x hx) hd hp
      (centered_stress_lipschitz hb sf pf sg pg hf hg x hx)
  have a : Continuous (fun x => 25*B^2*(iteratedDeriv 2 (f-g) x)^2) :=
    continuous_const.mul ((smooth_jet su 2).pow 2)
  have b : Continuous (fun x => 100*B*D*(iteratedDeriv 2 g x)^2) :=
    continuous_const.mul ((smooth_jet sg 2).pow 2)
  have c : Continuous (fun x => 1024*B^6*(iteratedDeriv 1 (f-g) x)^2) :=
    continuous_const.mul ((smooth_jet su 1).pow 2)
  have d : Continuous (fun x => 16384*B^4*D*(iteratedDeriv 1 g x)^2) :=
    continuous_const.mul ((smooth_jet sg 1).pow 2)
  have ab : Continuous (fun x => 25*B^2*(iteratedDeriv 2 (f-g) x)^2 +
      100*B*D*(iteratedDeriv 2 g x)^2) := a.add b
  have abc : Continuous (fun x => 25*B^2*(iteratedDeriv 2 (f-g) x)^2 +
      100*B*D*(iteratedDeriv 2 g x)^2 + 1024*B^6*(iteratedDeriv 1 (f-g) x)^2) := ab.add c
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    ((((phaseNonlin_cont sf).sub (phaseNonlin_cont sg)).pow 2).intervalIntegrable ..)
    ((((a.add b).add c).add d).intervalIntegrable ..) point
  simp only [Pi.add_apply,Pi.pow_apply,Pi.sub_apply] at cmp
  rw [intervalIntegral.integral_add (abc.intervalIntegrable ..) (d.intervalIntegrable ..),
    intervalIntegral.integral_add (ab.intervalIntegrable ..) (c.intervalIntegrable ..),
    intervalIntegral.integral_add (a.intervalIntegrable ..) (b.intervalIntegrable ..)] at cmp
  simp only [intervalIntegral.integral_const_mul] at cmp
  exact cmp.trans (integral_bound hb (jetEn_nonneg 1 _) (jetEn_nonneg 2 _) g₁ g₂)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.nonlinear_difference
