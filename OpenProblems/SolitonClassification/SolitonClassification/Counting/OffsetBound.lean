import SolitonClassification.Counting.RotateStation

/-! # Coincidence with the first sheet forces a bounded second phase offset -/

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

variable {s : Series} {a b d e x y : ℕ → ℝ} {θ r t : ℝ} {z : Frame}

theorem centered_change (s : Series) (θ : ℝ) (a d β : ℕ → ℝ) (o : ℕ → ℂ)
    (n : ℕ) (x : ℝ) :
    longitudinal s θ a d β n x=(s.lane θ a d β o n).X x-(s.lane θ a d β o n).X 0 := by
  rw [(lane_origin s θ a d β o n).1]
  simp only [longitudinal,lane,planeTrack,zoom,initialGap,H,←Complex.sub_re,
    ←smul_sub,←mul_sub,sub_sub_sub_cancel_right]

theorem second_projection (h : s.Pairing θ a d b e z r)
    (v : ∀ᶠ n in atTop, rigid (s.p n) (a n)=rigid (s.p n) (b n))
    (l : Tendsto x atTop (𝓝 t)) (m : ∀ᶠ n in atTop, s.meet d e n (x n) (y n)) :
    Tendsto (fun n => longitudinal s θ b e (s.axis a d) n (-y n))
      atTop (𝓝 (Series.factor z*travel t-leadGap z r)) := by
  have w := (left_centered h.left).x.follow l
  have u := (h.right.centered h.gap).x.follow (tendsto_const_nhds (x:=(0:ℝ)))
  simp only [travel_zero,mul_zero,zero_add,add_zero] at u w
  apply (w.sub u).congr'
  filter_upwards [v,m] with n q p
  have k := ((hit_iff h.right.zero q (x n) (y n)).mpr p).1
  change (s.leftArc θ a d n).X (x n)+ -(s.rightArc θ a d b e n).X (-y n)=0 at k
  rw [show (s.leftArc θ a d n).X (x n)=(s.rightArc θ a d b e n).X (-y n) by linarith]
  exact (centered_change s θ b e (s.axis a d) (s.anchor a d) n (-y n)).symm

theorem bound_second (h : s.Pairing θ a d b e z r) (p : Station s b e θ z)
    (v : ∀ᶠ n in atTop, rigid (s.p n) (a n)=rigid (s.p n) (b n))
    (l : Tendsto x atTop (𝓝 t)) (m : ∀ᶠ n in atTop, s.meet d e n (x n) (y n))
    (w : Tendsto (clockAt s (fun n => -y n)) atTop (𝓝 0)) :
    ∃ R, ∀ᶠ n in atTop, y n∈Icc (-R) R := by
  obtain ⟨R,k⟩ := p.bounded h.right.aligned w (second_projection h v l m)
  exact ⟨R,k.mono fun n q => ⟨by linarith [q.2],by linarith [q.1]⟩⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.second_projection
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.bound_second
