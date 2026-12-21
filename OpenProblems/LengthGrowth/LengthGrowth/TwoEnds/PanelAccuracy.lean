import LengthGrowth.TwoEnds.ArmAccuracy

/-! # Each outward panel covers the central region and retains the same decay estimates -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Gauge

namespace Strip
variable (S : Strip a η C)

theorem arm_lower (hx : S.In x) (t : ℝ) : S.len t/2 ≤ S.P.armLength x t := by
  have h := S.length t
  have k := (Chart.mono h (S.move hx t)).monotone (show S.len t/2 ≤ S.len t by linarith)
  rw [(Chart.origin (w := 0) (r := 0) h _ (s := S.len t/2) (by linarith)).1,
    (Chart.last (w := 0) (r := 0) h _ (s := S.len t) (by linarith)).1] at k
  exact k

theorem panel_accuracy (b : Accurate S.R a.w η C) (hx : S.In x) (ht : 0 ≤ t)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |S.P.unitValue x t s - a.k ((S.P.panel x).X t s)| ≤ exp (-η*t)/100 ∧
      ((S.P.panel x).X t s ≤ 48 →
        |S.P.unitSlope x t s - a.p ((S.P.panel x).X t s)| ≤ exp (-η*t)/500) := by
  have h := zero_le_one.trans (S.length t)
  have i : S.len t*s ∈ Icc 0 (S.len t) :=
    ⟨mul_nonneg h hs.1,mul_le_of_le_one_right h hs.2⟩
  rw [S.P.panel_place x t s (S.length t)]
  exact ⟨S.accuracy b hx ht i,S.core_accuracy b hx ht i⟩

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.panel_accuracy
