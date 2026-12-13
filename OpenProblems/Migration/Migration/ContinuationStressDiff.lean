import Migration.ContinuationStressDiffYoung

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 800000

private theorem optimize_stress {B E z M : ℝ} (hb : 1 ≤ B)
    (h : |z| ≤ 4*M) (bound : ∀ a : ℝ, 0 ≤ a → a*M ≤ B*E + B^2*a^2) :
    z^2 ≤ 64*B^3*E := by
  have bp : 0 < B := zero_lt_one.trans_le hb
  have hm : 0 ≤ M := by linarith only [abs_nonneg z,h]
  have q := bound (M/(2*B^2)) (by positivity)
  field_simp at q
  have r := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at r
  linarith only [q,r]

/-- Lipschitz bound for the mean-zero primitive of the stress difference. -/
theorem centered_stress_lipschitz_strong {B : ℝ} (hb : 1 ≤ B) {f g : ℝ → ℝ}
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period)
    (hf : jetEn 1 f + jetEn 2 f ≤ B) (hg : jetEn 1 g + jetEn 2 g ≤ B)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    ((integralStress f x - average (integralStress f)) -
      (integralStress g x - average (integralStress g)))^2 ≤
      64*B^3*(jetEn 1 (f-g)+jetEn 2 (f-g)) :=
  optimize_stress hb (centered_stress_l1 sf sg x hx) (stress_diff_young hb sf pf sg pg hf hg)

theorem centered_stress_lipschitz {B : ℝ} (hb : 1 ≤ B) {f g : ℝ → ℝ}
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period)
    (hf : jetEn 1 f + jetEn 2 f ≤ B) (hg : jetEn 1 g + jetEn 2 g ≤ B)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    ((integralStress f x - average (integralStress f)) -
      (integralStress g x - average (integralStress g)))^2 ≤
      4096*B^4*(jetEn 1 (f-g)+jetEn 2 (f-g)) := by
  have b : 0 ≤ B := zero_le_one.trans hb
  have b₃ : 0 ≤ B^3 := by positivity
  have hy := add_nonneg (jetEn_nonneg 1 (f-g)) (jetEn_nonneg 2 (f-g))
  refine (centered_stress_lipschitz_strong hb sf pf sg pg hf hg x hx).trans
    (mul_le_mul_of_nonneg_right ?_ hy)
  linarith only [b₃, mul_nonneg b₃ (sub_nonneg.mpr hb)]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.centered_stress_lipschitz
