import SolitonClassification.Counting.FastErrors

/-! # Longitudinal derivative at offsets of vanishing slow time without a phase bound -/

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

def longitudinal (s : Series) (θ : ℝ) (a d β : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  (s.lane θ a d β (s.anchor a d) n).X t

theorem longitudinal_zero (s : Series) (θ : ℝ) (a d β : ℕ → ℝ) (n : ℕ) :
    longitudinal s θ a d β n 0=0 := by
  simp only [longitudinal,(lane_origin ..).1,gap_self,Pi.zero_apply,Complex.zero_re]

theorem Station.speed_error (k : Station s a d θ z)
    (u : Tendsto β atTop (𝓝 z.2)) (h : Tendsto (clockAt s x) atTop (𝓝 0)) :
    Tendsto (fun n => deriv (longitudinal s θ a d β n) (x n)-Series.factor z*M (x n)^2)
      atTop (𝓝 0) := by
  have v := k.speed h
  have p : Tendsto (fun n => s.offset a d β n (x n)) atTop (𝓝 0) := by
    simpa only [sub_self] using! (k.near x h).snd_nhds.sub u
  have q := (v.mul ((continuous_cos.tendsto 0).comp p)).sub_const (Series.factor z)
  have m := (v.mul_const (atPhase vW θ)).mul ((continuous_sin.tendsto 0).comp p)
  rw [cos_zero,mul_one,sub_self] at q
  rw [sin_zero,mul_zero] at m
  have y := (small_periodic q x (M_c.pow 2) (fun t => congrArg (fun x : ℝ => x^2) (M_p t))).add (small_periodic m x V_c V_p)
  rw [zero_add] at y
  apply y.congr'
  filter_upwards [k.sample] with n b
  unfold longitudinal
  rw [(lane_d (s:=s) (a:=a) (β:=β) (o:=s.anchor a d) k.zero b _).1.deriv]
  simp only [Function.comp_apply,alongSpeed,Pi.pow_apply]
  ring

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Station.speed_error
