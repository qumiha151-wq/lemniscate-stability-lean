import SolitonClassification.Counting.ScaledDeterminant

/-! # Quadratic speed and the scaled vertical gap of the actual arcs. -/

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

theorem lane_flat (h : s.Located θ a d β z) (w : s.Focused a d β) (o : ℕ → ℂ) :
    FlatSpeed (s.lane θ a d β o) s.H (Series.factor z) := by
  refine ⟨(h.moving o).diff,?_,?_⟩
  · intro u v
    have t := (h.speed o 0).2
    rw [V_at_start,mul_one] at t
    exact substitute_zero (P:=fun n => deriv (s.lane θ a d β o n).Y) t v
  · intro u v
    obtain ⟨p,q⟩ := h.quadratic w
    refine ⟨_,_,substitute_zero (P:=s.bend a d β) p v,substitute_zero (P:=s.tiltError θ a d β) q v,?_⟩
    filter_upwards [h.sample] with n j
    rw [(lane_d (s:=s) (a:=a) (β:=β) (o:=o) h.zero j (u n)).1.deriv,exact_speed]

theorem vertical_gap (q : Opening θ z s.H (s.atFrame a d) (s.atFrame b e))
    (v : Tendsto (s.atFrame a d) atTop (𝓝 z)) :
    VerticalBalance (s.leftArc θ a d) (Series.reverse (s.rightArc θ a d b e)) s.H := by
  obtain ⟨c,_,w⟩ := q.gap
  have h := ((Complex.continuous_im.tendsto _).comp ((s.align_limit v.snd_nhds).mul w)).const_mul (atPhase vW θ)
  refine ⟨_,h.congr ?_⟩
  intro n
  simp only [Function.comp_apply,Series.reverse,Track.reverse,leftArc,rightArc,neg_zero,(lane_origin ..).2,
    initialGap,anchor,Series.axis,Complex.real_smul,
    Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    Complex.sub_re,Complex.sub_im]
  ring

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.lane_flat
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.vertical_gap
