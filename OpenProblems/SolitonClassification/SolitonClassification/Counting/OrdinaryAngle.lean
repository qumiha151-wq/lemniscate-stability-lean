import SolitonClassification.Counting.AngularVelocity

/-! # The remaining angles converge to a universal function of the wave phase. -/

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

theorem ordinary_limit {r u : ℝ} (k : Zero θ) (p : s.Pairing θ a d b e z r)
    (R : ∀ᶠ n in atTop, rigid (s.p n) (a n)=rigid (s.p n) (b n))
    (i : Tendsto x atTop (𝓝 u)) (j : Tendsto y atTop (𝓝 u))
    (l : u∈Ioo (-crest) crest) (m : u≠0) :
    Tendsto (fun n => sine s d e n (x n) (y n)) atTop (𝓝 (ordinaryAngle u)) := by
  have p₁ : Moving (s.leftArc θ a d) z := p.left.moving _
  have p₂ : Moving (Series.reverse (s.rightArc θ a d b e)) z := (p.right.moving _).backwards
  have et := exact_det p₁ p₂ i j
  have w := Series.factor_pos p.left.live
  have t := along_focus (P:=s.speedAt d)
    (speed_limit p.left.sample p.left.state p.left.live u) i
  have t' := along_focus (P:=s.speedAt e)
    (speed_limit p.right.sample p.right.state p.right.live (-u)) j.neg
  have b₁ := (t.mul t').abs
  rw [←sq,abs_of_pos (by positivity)] at b₁
  have b₂ : (Series.factor z)^2≠0 := by positivity
  have j₁ := et.abs.div b₁ b₂
  rw [abs_of_pos (mul_pos (sq_pos_of_pos w) (ordinary_pos l m)),
    mul_div_cancel_left₀ _ b₂] at j₁
  apply j₁.congr'
  filter_upwards [R,b₁.eventually_ne b₂] with n r J
  rw [Pi.div_apply,angle_exact k r,div_eq_iff J,mul_comm]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.ordinary_limit
