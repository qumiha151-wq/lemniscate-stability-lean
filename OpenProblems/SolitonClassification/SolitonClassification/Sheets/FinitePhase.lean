import SolitonClassification.Sheets.CrossingStability

/-! # Stability of the slow state under an arbitrary fixed phase change -/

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

def block (s : Series) (a d : ℕ → ℝ) (n : ℕ) : Start Coeff Frame :=
  (((s.H n)⁻¹,forcingOf (s.p n)),s.atFrame a d n)

theorem block_limit (h : Tendsto (s.atFrame a d) atTop (𝓝 z)) :
    Tendsto (s.block a d) atTop (𝓝 ((0,0),z)) :=
  (s.high.inv_tendsto_atTop.prodMk_nhds
    (s.high.inv_tendsto_atTop.prodMk_nhds s.limit)).prodMk_nhds h

theorem short_stays (v : s.Sampled d θ) (h : Tendsto (s.atFrame a d) atTop (𝓝 z))
    (i : 0<z.1.2) (r : ℝ) :
    Tendsto (s.atFrame a (s.phaseShift d r)) atTop (𝓝 z) := by
  obtain ⟨J,t⟩ := window_exists i θ r
  have u := LocalStep.pulse t s.high (s.high.inv_tendsto_atTop.prodMk_nhds s.limit)
    (Filter.EventuallyEq.refl _ _)
  exact (u.stays h).congr' (s.realize t v h)

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.short_stays
