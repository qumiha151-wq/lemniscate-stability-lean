import SolitonClassification.Counting.RestoredAngle

/-! # The sharp crossing-angle constant for opposite phases. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

open LocalArc

variable {s : Series} {θ : ℝ} {a d b e β x y : ℕ → ℝ} {z : Frame}

def angularCoefficient (θ : ℝ) (z : Frame) :=
  angleConstant (Series.factor z) (Sheets.coefficient θ z)

def AngleLimit (s : Series) (d e x y : ℕ → ℝ) (θ : ℝ) (z : Frame) :=
  Tendsto (fun n => twoThirds (s.H n)*sine s d e n (x n) (y n))
    atTop (𝓝 (angularCoefficient θ z))

theorem scaled_angle (k : Zero θ) (p : s.Pairing θ a d b e z (1/2))
    (q : Opening θ z s.H (s.atFrame a d) (s.atFrame b e))
    (u : s.Focused b e (s.axis a d))
    (r : ∀ᶠ n in atTop, rigid (s.p n) (a n)=rigid (s.p n) (b n))
    (i : Tendsto x atTop (𝓝 0)) (j : Tendsto y atTop (𝓝 0))
    (m : ∀ᶠ n in atTop, s.meet d e n (x n) (y n)) :
    AngleLimit s d e x y θ z := by
  have h : Meeting (s.leftArc θ a d) (Series.reverse (s.rightArc θ a d b e)) x y := by
    filter_upwards [r,m] with n R w
    exact (hit_iff k R _ _).mpr w
  have l := lane_flat p.left (s.focus_same a d) (s.anchor a d)
  have v := (lane_flat p.right u (s.anchor a d)).back
  have w := Series.factor_pos p.left.live
  have et := h.det l v i j (fun n => (s.p n).Hp) (p.opens q)
    (vertical_gap q p.left.state) w s.high
  have t := substitute_zero (P:=s.speedAt d) (speed_limit p.left.sample p.left.state p.left.live 0) i
  have s' := substitute_zero (P:=s.speedAt e) (speed_limit p.right.sample p.right.state p.right.live 0)
    (show Tendsto (fun n => -y n) atTop (𝓝 0) by simpa using! j.neg)
  have b₁ := (t.mul s').abs
  rw [←sq,abs_of_pos (by positivity)] at b₁
  have b₂ : (Series.factor z)^2≠0 := by positivity
  have j₁ := et.abs.div b₁ b₂
  have h₀ : 0≤angleConstant (Series.factor z) (Sheets.coefficient θ z) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) h₀),mul_div_cancel_left₀ _ b₂] at j₁
  apply j₁.congr'
  filter_upwards [r,b₁.eventually_ne b₂] with n R J
  have Q : 0≤twoThirds (s.H n) := Real.rpow_nonneg (s.p n).Hp.le _
  rw [Pi.div_apply,abs_mul,abs_of_nonneg Q,angle_exact k R,div_eq_iff J]
  ring

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.scaled_angle
