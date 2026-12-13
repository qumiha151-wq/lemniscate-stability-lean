import Migration.FluxFinal

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open Flow PhysicalModes
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Centered differences at radius 1/360 in the scaled arclength coordinate. -/
private theorem centered_side {f g j : ℝ → ℝ}
    (df : ∀ y, HasDerivAt f (g y) y) (dg : ∀ y, HasDerivAt g (j y) y)
    (small : ∀ y, |f y| ≤ 4/100000) (bd : ∀ y, |j y| ≤ 21/2) :
    g 0 ≤ 3/100 := by
  let G := fun y => g y + g (-y) + 21*y
  have dG (y : ℝ) : HasDerivAt G (j y - j (-y) + 21) y := by
    apply (((dg y).add ((dg (-y)).comp y (hasDerivAt_id' y).neg)).add
      ((hasDerivAt_id' y).const_mul 21)).congr_deriv
    ring
  have inc : Monotone G := by
    apply monotone_of_deriv_nonneg (fun y => (dG y).differentiableAt)
    intro y
    rw [(dG y).deriv]
    linarith only [(abs_le.mp (bd y)).1,(abs_le.mp (bd (-y))).2]
  let F := fun y => f y - f (-y) + 21/2*y^2 - G 0*y
  have dF (y : ℝ) : HasDerivAt F (G y - G 0) y := by
    apply ((((df y).sub ((df (-y)).comp y (hasDerivAt_id' y).neg)).add
      (((hasDerivAt_id' y).pow 2).const_mul (21/2))).sub
        ((hasDerivAt_id' y).const_mul (G 0))).congr_deriv
    dsimp only [G]
    ring
  have mono : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y _ => (dF y).continuousAt.continuousWithinAt)
      (fun y _ => (dF y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [(dF y).deriv]
    exact sub_nonneg.mpr (inc (interior_subset hy))
  have cmp := mono (show (0 : ℝ) ∈ Ici 0 by simp)
    (show 1/360 ∈ Ici (0:ℝ) by norm_num) (by norm_num)
  simp only [F,G,neg_zero] at cmp
  linarith only [cmp,(abs_le.mp (small (1/360))).2,(abs_le.mp (small (-(1/360)))).1]

theorem gradient_gap {Y : ℝ → ℂ} {σ : ℝ} (pos : 0 < σ) (v u w t : Field Y σ)
    (h1 : v.grad = w.val) (h2 : u.grad = t.val)
    (hspeed : ∃ R : ℝ, 0 < R ∧ ∀ x, speed Y x = R)
    (hd : ∀ x, |v.val x-u.val x| ≤ 4/100000)
    (hw : ∀ x, |w.grad x| ≤ 8) (ht : ∀ x, |t.grad x| ≤ 5/2) (x : ℝ) :
    |w.val x-t.val x| ≤ 3/100 := by
  obtain ⟨R,hR,eq⟩ := hspeed
  let a := fun y => x + σ/R*y
  have da (y : ℝ) : HasDerivAt a (σ/R) y :=
    (((hasDerivAt_id' y).const_mul (σ/R)).const_add x).congr_deriv (mul_one _)
  have d (q : Field Y σ) (y : ℝ) : HasDerivAt (fun z => q.val (a z)) (q.grad (a y)) y := by
    apply ((q.rate (a y)).comp y (da y)).congr_deriv
    rw [eq]
    field_simp [pos.ne',hR.ne']
  have dv (y : ℝ) : HasDerivAt (fun z => v.val (a z)) (w.val (a y)) y := by
    rw [← h1]; exact d v y
  have du (y : ℝ) : HasDerivAt (fun z => u.val (a z)) (t.val (a y)) y := by
    rw [← h2]; exact d u y
  have bound (y : ℝ) : |w.grad (a y) - t.grad (a y)| ≤ 21/2 :=
    (abs_sub ..).trans ((add_le_add (hw _) (ht _)).trans_eq (by norm_num))
  have upper := centered_side (fun y => (dv y).sub (du y))
    (fun y => (d w y).sub (d t y)) (fun y => hd (a y)) bound
  have lower := centered_side (fun y => (du y).sub (dv y))
    (fun y => (d t y).sub (d w y)) (fun y => by rw [Pi.sub_apply, abs_sub_comm]; exact hd (a y))
    (fun y => by rw [abs_sub_comm]; exact bound y)
  simp only [a,mul_zero,add_zero] at upper lower
  exact abs_le.mpr ⟨by linarith only [lower],upper⟩

theorem current_fields {Y : ℝ → ℂ} {σ : ℝ} (pos : 0 < σ) (sm : ContDiff ℝ ∞ Y)
    (reg : ∀ x, deriv Y x ≠ 0) (per : Function.Periodic Y period) :
    ∃ v w : Field Y σ, v.val = (fun x => σ * curvature Y x) ∧
      w.val = (fun x => σ^2 * curvatureGradient Y x) ∧
      w.grad = (fun x => σ^3 * curvatureSecond Y x) ∧ v.grad = w.val := by
  let v : Field Y σ :=
    { val := fun x => σ * curvature Y x
      grad := fun x => σ^2 * curvatureGradient Y x
      rate := fun x => by
        apply ((curvature_hasDerivAt sm reg x).const_mul σ).congr_deriv
        field_simp [pos.ne']
      cont := continuous_const.mul (curvatureGradient_smooth sm reg).continuous
      ends := by
        rw [show curvature Y period = curvature Y 0 by simpa using curvature_periodic sm reg per 0] }
  let w : Field Y σ :=
    { val := fun x => σ^2 * curvatureGradient Y x
      grad := fun x => σ^3 * curvatureSecond Y x
      rate := fun x => by
        apply ((curvatureGradient_hasDerivAt sm reg x).const_mul (σ^2)).congr_deriv
        field_simp [pos.ne']
      cont := continuous_const.mul (curvatureSecond_smooth sm reg).continuous
      ends := by
        rw [show curvatureGradient Y period = curvatureGradient Y 0 by
          simpa using curvatureGradient_periodic sm reg per 0] }
  exact ⟨v,w,rfl,rfl,rfl,rfl⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.gradient_gap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.current_fields
