import SolitonClassification.Sheets.PhasePath

/-! # Scaled deviations on a moving phase interval -/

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

variable {s : Series} {a d : ℕ → ℝ} {θ : ℝ} {z : Frame}

def seen (s : Series) (a d : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  s.atFrame a (s.phaseShift d x) n

@[simp] theorem seen_zero (s : Series) (a d : ℕ → ℝ) (n : ℕ) :
    s.seen a d n 0=s.atFrame a d n := by simp [seen,atFrame,phaseShift,windowTime]

theorem seen_shift (s : Series) (a d : ℕ → ℝ) (n : ℕ) (x r : ℝ) :
    s.seen a (s.phaseShift d r) n x=s.seen a d n (x+r) := by
  unfold seen atFrame phaseShift windowTime
  congr 1
  ring

theorem local_response {α : Type} {l : Filter α} {m : α → ℕ} {x : α → ℝ}
    {r t : ℝ} (v : s.Sampled d θ) (h : Tendsto (s.atFrame a d) atTop (𝓝 z))
    (i : 0<z.1.2) (u : Tendsto m l atTop) (b : Tendsto x l (𝓝 t))
    (y : ∀ᶠ w in l, x w∈Icc (0:ℝ) 1) :
    ∃ V : Frame, Tendsto (fun w => s.H (m w) •
      (s.seen a d (m w) (r*x w)-s.atFrame a d (m w))) l (𝓝 V) := by
  obtain ⟨S,c,p⟩ := phase_section θ r i
  have q := (block_limit h).comp u
  have e := (c.tendsto.comp q).eval
    ((tendsto_const_nhds (x:=(⊤:Index))).prodMk_nhds ((clip_c.tendsto t).comp b))
  refine ⟨_,e.congr' ?_⟩
  filter_upwards [q.eventually p,u.eventually s.safe,u.eventually v,y] with w a₁ a₂ a₃ a₄
  exact (phase_correct a₂ a₃ a₁ a₄).symm

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.seen_shift
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.local_response
