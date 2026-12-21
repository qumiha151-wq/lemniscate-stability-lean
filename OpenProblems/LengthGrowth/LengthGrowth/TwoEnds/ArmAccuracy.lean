import LengthGrowth.TwoEnds.UniformThreshold

/-! # Compare against the profile in true arclength using monotonicity of the end chart -/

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

theorem accuracy (b : Accurate S.R a.w η C) (hx : S.In x) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (S.len t)) :
    |S.P.curvature x t s - a.k (S.P.place x t s)| ≤ exp (-η*t)/100 := by
  have h := S.length t
  have e := S.low_small b hx ht hs 0
  change |truncated a (S.len t) s + S.P.low x 0 t s -
    a.k (Chart.coord (S.len t) (S.P.move x t) s)| ≤ _
  rcases le_total s (S.len t/8) with k|k
  · rw [(Chart.origin (w := 0) (r := 0) h _ (s := s) (by linarith)).1,
      truncated,core_one h k,one_mul,add_sub_cancel,add_sub_cancel_left]
    linarith [exp_pos (-η*t)]
  have v := (Chart.mono h (S.move hx t)).monotone k
  rw [(Chart.origin (s := S.len t/8) (w := 0) (r := 0) h _ (by linarith)).1] at v
  have p : |truncated a (S.len t) s - 1| ≤ 2/10^10 * exp (-η*t) := by
    rw [truncated,add_sub_cancel_left,abs_mul,abs_of_nonneg (core_nonneg _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (core_le_one _ _)).trans (S.tail_small b ht k)
  have q := S.tail_small b ht v
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp p).1,(abs_le.mp p).2,
    (abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp q).1,(abs_le.mp q).2,exp_pos (-η*t)])

theorem core_accuracy (b : Accurate S.R a.w η C) (hx : S.In x) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (S.len t)) (k : S.P.place x t s ≤ 48) :
    |S.P.slope x t s - a.p (S.P.place x t s)| ≤ exp (-η*t)/500 := by
  have h := S.length t
  have r := S.long_enough b t
  have i := (Chart.origin (w := 0) (r := 0) h (S.P.move x t) (s := 48) (by linarith)).1
  have p : s ≤ 48 := (Chart.mono h (S.move hx t)).le_iff_le.mp (k.trans_eq i.symm)
  have j := Chart.origin (w := 0) (r := 0) h (S.P.move x t) (s := s) (by linarith)
  have g : truncated a (S.len t) =ᶠ[𝓝 s] a.k := by
    filter_upwards [gt_mem_nhds (show s < S.len t/8 by linarith)] with u hu
    rw [truncated,core_one h (le_of_lt hu),one_mul,add_sub_cancel]
  erw [Wing.slope,g.deriv_eq,a.k_first,Wing.invJ,j.2.1,inv_one,one_mul,Wing.place,j.1,
    add_sub_cancel_left]
  exact (S.low_small b hx ht hs 1).trans_eq (by ring)

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.accuracy
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.core_accuracy
