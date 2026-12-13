import Migration.LabelFinal

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate Flow
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- Interpolate from both endpoints of one period. The unknown affine
slope cancels, leaving at most half a period times the derivative error. -/
theorem periodic_slope_upper {F v : ℝ → ℝ} {p c δ : ℝ} (pos : 0 < p) (hn : 0 ≤ δ)
    (per : Function.Periodic F p)
    (hd : ∀ y, HasDerivAt (fun x => F x + c*x) (v y) y)
    (herr : ∀ y ∈ Icc 0 p, |v y| ≤ δ) (x : ℝ) :
    F x ≤ F 0 + δ*p/2 := by
  obtain ⟨y,hy,eq⟩ := per.exists_mem_Ico₀ pos x
  rw [eq]
  have bound (z : ℝ) (hz : z ∈ Icc 0 p) : F y + c*y - (F z + c*z) ≤ δ * |y-z| := by
    have h := (convex_Icc (0:ℝ) p).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hd u).hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact herr u hu)
      hz (Ico_subset_Icc_self hy)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have left := bound 0 ⟨le_rfl,pos.le⟩
  have right := bound p ⟨pos.le,le_rfl⟩
  have last : F p = F 0 := by simpa only [zero_add] using per 0
  rw [sub_zero,abs_of_nonneg hy.1] at left
  rw [last,abs_of_nonpos (sub_nonpos.mpr hy.2.le)] at right
  apply le_of_mul_le_mul_left _ pos
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hy.2.le),
    mul_le_mul_of_nonneg_left right hy.1,mul_nonneg hn (sq_nonneg (p-2*y))]

/-- Upper height certificate from a nonnegative periodic primitive.
The discarded mean is retained as a constant slope and cancels exactly. -/
theorem Panel.top_factor (P : Panel) {A : ℝ → ℝ} (ha : ∀ x, 0 ≤ A x)
    (hp : Function.Periodic A period) (da : Differentiable ℝ A)
    (err : ∀ x ∈ Icc 0 period, |deriv A x + (direction (P.f 0 x)).im| ≤ 1/10^6)
    (scale : P.ρ 0 ≤ 19/2) (base : (P.b 0).im + P.ρ 0 * A 0 ≤ -(71/10000)) :
    ∀ x, (P.Y 0 x).im ≤ -(7/1000) := by
  let F := fun x => (P.Y 0 x).im + P.ρ 0 * A x
  let c := P.ρ 0 * (centreDir P.f 0).im
  let v := fun y => P.ρ 0 * (deriv A y + (direction (P.f 0 y)).im)
  obtain ⟨_,_,anchor,py,vel⟩ := raw_properties P.sf P.sr P.sb P.pf
  have hr := P.hr 0 P.start
  have per : Function.Periodic F period := by
    intro x
    simp only [F,Panel.Y,py 0 x,hp x]
  have d (y : ℝ) : HasDerivAt (fun x => F x + c*x) (v y) y := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (vel 0 y)
    apply ((h.add ((da y).hasDerivAt.const_mul (P.ρ 0))).add
      ((hasDerivAt_id' y).const_mul c)).congr_deriv
    simp only [v,c,Complex.imCLM_apply,Complex.mul_im,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have small (y : ℝ) (hy : y ∈ Icc 0 period) : |v y| ≤ (19/2)*(1/10^6) := by
    unfold v
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul scale (err y hy) (abs_nonneg _) (by norm_num)
  have start : F 0 ≤ -(71/10000) := by
    simpa only [F,Panel.Y,anchor] using base
  have width : (19/2:ℝ)*(1/10^6)*period/2 ≤ 1/10000 := by
    unfold period
    linarith only [Real.pi_lt_d4]
  intro x
  have b := periodic_slope_upper (δ:=(19/2)*(1/10^6)) period_pos (by norm_num) per d small x
  have lower : (P.Y 0 x).im ≤ F x := le_add_of_nonneg_right (mul_nonneg hr.le (ha x))
  linarith only [lower,b,width,start]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.periodic_slope_upper
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.top_factor
