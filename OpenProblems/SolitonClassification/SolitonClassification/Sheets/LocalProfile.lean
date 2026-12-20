import SolitonClassification.Sheets.LanePositions

/-! # Physical arcs converge with their initial horizontal displacement retained -/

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

def anchor (s : Series) (a d : ℕ → ℝ) (n : ℕ) := draw (s.atFrame a d n)

def initialGap (s : Series) (a d β : ℕ → ℝ) (o : ℕ → ℂ) (n : ℕ) :=
  s.H n • (align (s.p n) (β n)*(s.anchor a d n-o n))

structure Centered (f : ℕ → Track) (z : Frame) (b : ℝ) : Prop where
  x : Near (fun n => (f n).X) (fun t => factor z*travel t+b) univ
  y : Near (fun n => (f n).Y) (fun t => factor z*M t) univ

variable {s : Series} {θ : ℝ} {a d β : ℕ → ℝ} {o : ℕ → ℂ} {z : Frame} {b : ℝ}

theorem gap_self (s : Series) (a d β : ℕ → ℝ) :
    s.initialGap a d β (s.anchor a d)=0 := by
  funext n
  simp [initialGap]

theorem lane_origin (s : Series) (θ : ℝ) (a d β : ℕ → ℝ) (o : ℕ → ℂ) (n : ℕ) :
    (s.lane θ a d β o n).X 0=(s.initialGap a d β o n).re ∧
    (s.lane θ a d β o n).Y 0= -atPhase vW θ*(s.initialGap a d β o n).im := by
  simp [lane,planeTrack,zoom,initialGap,windowTime,anchor,atFrame,H,drawn]

theorem Located.centered (h : s.Located θ a d β z)
    (l : Tendsto (s.initialGap a d β o) atTop (𝓝 (b:ℂ))) :
    Centered (s.lane θ a d β o) z b := by
  have x : Tendsto (fun n => (s.lane θ a d β o n).X 0) atTop (𝓝 b) := by
    simp_rw [(lane_origin s θ a d β o _).1]
    simpa using! (Complex.continuous_re.tendsto _).comp l
  have y : Tendsto (fun n => (s.lane θ a d β o n).Y 0) atTop (𝓝 0) := by
    simp_rw [(lane_origin s θ a d β o _).2]
    simpa using! (((Complex.continuous_im.tendsto _).comp l).const_mul (-atPhase vW θ))
  refine ⟨add_origin (F:=fun n => (s.lane θ a d β o n).X) (fun t => (h.motion o t).1) x _,?_⟩
  intro t _
  simpa using! ((h.motion o t).2.add (y.comp tendsto_fst))

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.gap_self
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.lane_origin
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.centered
