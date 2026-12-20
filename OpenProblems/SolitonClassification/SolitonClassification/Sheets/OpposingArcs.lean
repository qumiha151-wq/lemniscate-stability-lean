import SolitonClassification.Sheets.AxisLimit

/-! # An oriented pair of physical arcs with zero phases a half wave apart -/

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

namespace Series

open LocalArc

def axis (s : Series) (a d : ℕ → ℝ) (n : ℕ) := (s.atFrame a d n).2

def leftArc (s : Series) (θ : ℝ) (a d : ℕ → ℝ) :=
  s.lane (θ+span) a d (s.axis a d) (s.anchor a d)

def rightArc (s : Series) (θ : ℝ) (a d b e : ℕ → ℝ) :=
  s.lane θ b e (s.axis a d) (s.anchor a d)

structure Pairing (s : Series) (θ : ℝ) (a d b e : ℕ → ℝ) (z : Frame) (r : ℝ) : Prop where
  left : s.Located (θ+span) a d (s.axis a d) z
  right : s.Located θ b e (s.axis a d) z
  gap : Tendsto (s.initialGap b e (s.axis a d) (s.anchor a d)) atTop (𝓝 (leadGap z r:ℂ))

def Isolated (s : Series) (θ : ℝ) (a d b e : ℕ → ℝ) (t : ℝ) :=
  Stable (s.leftArc θ a d) (reverse (s.rightArc θ a d b e)) t

variable {s : Series} {θ t r : ℝ} {a b d e : ℕ → ℝ} {z : Frame}

theorem left_centered (k : s.Located (θ+span) a d (s.axis a d) z) :
    Centered (s.leftArc θ a d) z 0 := by
  apply k.centered
  rw [gap_self,Complex.ofReal_zero]
  exact tendsto_const_nhds

theorem Pairing.ordinary (p : s.Pairing θ a d b e z r)
    (j : t∈Ioo (-crest) crest) (v : label t=r) (w : r≠1/2) :
    s.Isolated θ a d b e t :=
  ordinary_crossing (left_centered p.left) (p.right.centered p.gap)
    p.left.live j v (p.left.moving _) (p.right.moving _) w

theorem Pairing.opens (p : s.Pairing θ a d b e z r)
    (q : Opening θ z s.H (s.atFrame a d) (s.atFrame b e)) :
    Tendsto (fun n => s.H n*((s.leftArc θ a d n).X 0+
      (reverse (s.rightArc θ a d b e) n).X 0)) atTop (𝓝 (coefficient θ z)) := by
  have g := (opening_zoom q p.left.aligned).neg
  rw [neg_neg] at g
  apply g.congr
  intro n
  simp only [reverse,Track.reverse,leftArc,rightArc,neg_zero,(lane_origin ..).1,gap_self,
    Pi.zero_apply,Complex.zero_re,zero_add,mul_neg]

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Pairing.ordinary
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Pairing.opens
