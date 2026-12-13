import Migration.ClockworkFinal

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open Flow PhysicalModes
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A one-sided bound from a centered difference at arbitrary positive radius. -/
theorem centered_upper {f g j : ℝ → ℝ} {δ B h : ℝ} (hh : 0 < h)
    (df : ∀ y, HasDerivAt f (g y) y) (dg : ∀ y, HasDerivAt g (j y) y)
    (small : ∀ y, |f y| ≤ δ) (bd : ∀ y, |j y| ≤ B) :
    g 0 ≤ δ/h + B*h/2 := by
  let G := fun y => g y + g (-y) + (2*B)*y
  have dG (y : ℝ) : HasDerivAt G (j y - j (-y) + 2*B) y := by
    apply (((dg y).add ((dg (-y)).comp y (hasDerivAt_id' y).neg)).add
      ((hasDerivAt_id' y).const_mul (2*B))).congr_deriv
    ring
  have inc : Monotone G := by
    apply monotone_of_deriv_nonneg (fun y => (dG y).differentiableAt)
    intro y
    rw [(dG y).deriv]
    linarith only [(abs_le.mp (bd y)).1,(abs_le.mp (bd (-y))).2]
  let F := fun y => f y - f (-y) + B*y^2 - G 0*y
  have dF (y : ℝ) : HasDerivAt F (G y - G 0) y := by
    apply ((((df y).sub ((df (-y)).comp y (hasDerivAt_id' y).neg)).add
      (((hasDerivAt_id' y).pow 2).const_mul B)).sub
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
    (show h ∈ Ici (0:ℝ) from hh.le) hh.le
  simp only [F,G,neg_zero] at cmp
  rw [← sub_le_iff_le_add,le_div_iff₀ hh]
  linarith only [cmp,(abs_le.mp (small h)).2,(abs_le.mp (small (-h))).1]

/-- At radius 1/460 the error is at most 0.0092 + 17/1840. -/
theorem uniform_gradient {Y : ℝ → ℂ} {σ : ℝ} (pos : 0 < σ) (v u w t : Field Y σ)
    (h1 : v.grad = w.val) (h2 : u.grad = t.val)
    (hspeed : ∃ R : ℝ, 0 < R ∧ ∀ x, speed Y x = R)
    (hd : ∀ x, |v.val x-u.val x| ≤ 2/100000)
    (hw : ∀ x, |w.grad x| ≤ 6) (ht : ∀ x, |t.grad x| ≤ 5/2) (x : ℝ) :
    |w.val x-t.val x| ≤ 19/1000 := by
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
  have bound (y : ℝ) : |w.grad (a y) - t.grad (a y)| ≤ 17/2 :=
    (abs_sub ..).trans ((add_le_add (hw _) (ht _)).trans_eq (by norm_num))
  have upper := centered_upper (show (0:ℝ) < 1/460 by norm_num) (fun y => (dv y).sub (du y))
    (fun y => (d w y).sub (d t y)) (fun y => hd (a y)) bound
  have lower := centered_upper (show (0:ℝ) < 1/460 by norm_num) (fun y => (du y).sub (dv y))
    (fun y => (d t y).sub (d w y)) (fun y => by rw [Pi.sub_apply, abs_sub_comm]; exact hd (a y))
    (fun y => by rw [abs_sub_comm]; exact bound y)
  simp only [a,mul_zero,add_zero] at upper lower
  exact abs_le.mpr ⟨by linarith only [lower],by linarith only [upper]⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.centered_upper
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.uniform_gradient
