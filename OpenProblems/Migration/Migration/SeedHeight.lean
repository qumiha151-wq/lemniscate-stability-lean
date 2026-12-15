import Migration.SeedClosure

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {q H : ℝ → ℝ} {P : ℝ → ℂ}

def heightZero (H : ℝ → ℝ) := 7/32-8*H 0

theorem Fits.cosine (h : Fits q P) {a : ℝ} (ha : |a| ≤ 1/10^5) {x : ℝ}
    (hx : x ∈ Icc 0 period) : |Real.cos (perturb q a x) - (P x).re| ≤ 1/10^4 := by
  have b := (Complex.abs_re_le_norm _).trans (h.close hx)
  rw [Complex.sub_re,direction,Complex.exp_mul_I] at b
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,mul_one,sub_zero,add_zero] at b
  have e := Real.abs_cos_sub_cos_le (perturb q a x) (q x)
  have d : |perturb q a x-q x| ≤ 1/10^5 := by
    rw [perturb,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg a)).trans
      (by rwa [mul_one])
  exact (abs_sub_le _ (Real.cos (q x)) _).trans ((add_le_add (e.trans d) b).trans (by norm_num))

/-- The comparison height may be defined by a square, with no
normalization or quadrature of the support function. -/
structure Upper (P : ℝ → ℂ) (H : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ H
  rate : ∀ x ∈ Icc 0 period, |deriv H x - (P x).re| ≤ 1/10^4
  cap : ∀ x, H x ≤ 3/125

theorem Upper.height (b : Upper P H) (h : Fits q P) {a : ℝ} (ha : |a| ≤ 1/10^5)
    {y : ℝ → ℝ} (start : y 0 = heightZero H)
    (vel : ∀ x, HasDerivAt y (-8*Real.cos (perturb q a x)) x)
    {x : ℝ} (hx : x ∈ Icc 0 period) : 1/100 ≤ y x := by
  let f := fun t => y t + 8*H t
  have dv (t : ℝ) : HasDerivAt f (-8*Real.cos (perturb q a t)+8*deriv H t) t :=
    (vel t).add ((b.diff t).hasDerivAt.const_mul 8)
  have dd (t : ℝ) (ht : t ∈ Icc 0 period) :
      ‖-8*Real.cos (perturb q a t)+8*deriv H t‖ ≤ 16/10^4 := by
    rw [Real.norm_eq_abs]
    obtain ⟨a₁,a₂⟩ := abs_le.mp (h.cosine ha ht)
    obtain ⟨b₁,b₂⟩ := abs_le.mp (b.rate t ht)
    apply abs_le.mpr
    constructor <;> linarith only [a₁,a₂,b₁,b₂]
  have w := (convex_Icc (0:ℝ) period).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (dv t).hasDerivWithinAt) dd ⟨le_rfl,period_pos.le⟩ hx
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1] at w
  have pp : period ≤ 7 := by unfold period; linarith only [Real.pi_lt_d4]
  simp only [f,start,heightZero] at w
  linarith only [(abs_le.mp w).1,hx.2,pp,b.cap x]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fits.cosine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Upper.height
