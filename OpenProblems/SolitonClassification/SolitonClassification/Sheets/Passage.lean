import SolitonClassification.Sheets.FixedAdvances

/-! # Compare the same integer-wave segment on several nearby initial states -/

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

def lapControls (s : Series) (m : ℕ → ℕ) (n : ℕ) := controls (s.p n) (m n)
def freq (m : ℕ → ℕ) (n : ℕ) : Index := ((2*m n:ℕ):Index)

structure Passage (s : Series) (θ : ℝ) (m : ℕ → ℕ) (b : ℕ → ℝ)
    (z w : Frame) (G : ℕ → Frame → Frame) (A : Frame →L[ℝ] Frame) (B : Frame → Frame) : Prop where
  regular : Quadratic G z A B
  image : ∀ {x : ℕ → Frame}, Tendsto x atTop (𝓝 z) →
    Tendsto (fun n => G n (x n)) atTop (𝓝 w)
  follow : ∀ {a d : ℕ → ℝ}, s.Sampled d θ → Tendsto (s.atFrame a d) atTop (𝓝 z) →
    (fun n => G n (s.atFrame a d n)) =ᶠ[atTop] s.atFrame (a+b) (s.nextWave d m)

variable (s : Series) {θ T : ℝ} {m : ℕ → ℕ}

def Many (s : Series) (m : ℕ → ℕ) (T : ℝ) :=
  Tendsto m atTop atTop ∧ Tendsto (fun n => Cycles.duration (s.p n) (m n)) atTop (𝓝 T)

theorem Many.ctrl {s : Series} (y : s.Many m T) :
    Tendsto (s.lapControls m) atTop (𝓝 (Cycles.center T)) :=
  (y.2.prodMk_nhds s.high.inv_tendsto_atTop).prodMk_nhds s.limit

theorem Many.large {s : Series} (y : s.Many m T) :
    Tendsto (fun n => 2*m n) atTop atTop := by
  apply tendsto_atTop_mono _ y.1
  exact fun n => by omega

theorem Many.freq_limit {s : Series} (y : s.Many m T) :
    Tendsto (freq m) atTop (𝓝 ⊤) :=
  ENat.tendsto_natCast_nhds_top.comp y.large

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Many.ctrl
