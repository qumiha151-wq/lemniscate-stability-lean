import SolitonClassification.Counting.PhaseMean

/-! # Positive mean drift with a bounded periodic correction -/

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

variable {s : Series} {a d β x : ℕ → ℝ} {z : Frame} {θ : ℝ}

theorem Station.mean (k : Station s a d θ z) (u : Tendsto β atTop (𝓝 z.2))
    (h : Tendsto (clockAt s x) atTop (𝓝 0)) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (Series.factor z*γ)) ∧
      ∀ᶠ n in atTop, longitudinal s θ a d β n (x n)=
        b n*x n+Series.factor z*excess (x n) := by
  have m := lane_diff (a:=a) (β:=β) (o:=s.anchor a d) k.zero k.sample
  obtain ⟨y,q⟩ := choose_tail (m.mono fun n i => mean_point (F:=longitudinal s θ a d β n)
    i.1 (longitudinal_zero ..) (Series.factor z) (x n))
  have l := (k.speed_error u (small_inside (y:=y) h (q.mono fun _ j => j.1))).add_const
    (Series.factor z*γ)
  rw [zero_add] at l
  refine ⟨_,l,?_⟩
  filter_upwards [q] with n e
  rw [e.2,travel]
  ring

theorem bounded_phase {F x b : ℕ → ℝ} {B v C : ℝ}
    (p : 0<B) (i : 0<v) (u : Tendsto b atTop (𝓝 v))
    (h : ∀ᶠ n in atTop, F n=b n*x n+B*excess (x n))
    (w : ∀ᶠ n in atTop, |F n|≤C) :
    ∃ R, ∀ᶠ n in atTop, x n∈Icc (-R) R := by
  obtain ⟨D,_,q⟩ := periodic_scalar
    (continuous_iff_continuousAt.mpr fun y => (excess_d y).continuousAt) excess_p
  refine ⟨(C+B*D)/(v/2),?_⟩
  filter_upwards [u.eventually (lt_mem_nhds (half_lt_self i)),h,w] with n a y z
  have k := abs_sub (F n) (B*excess (x n))
  rw [y,add_sub_cancel_right,abs_mul,abs_of_pos ((_root_.half_pos i).trans a),
    abs_mul B,abs_of_pos p,←y] at k
  rw [mem_Icc,←abs_le,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (q (x n)) p.le,
    mul_le_mul_of_nonneg_right a.le (abs_nonneg (x n))]

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Station.mean
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.bounded_phase
