import SolitonClassification.Counting.PointReading

/-! # Small errors times bounded oscillations along arbitrary moving phases -/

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

theorem small_periodic {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0)) (x : ℕ → ℝ)
    {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f cycle) :
    Tendsto (fun n => u n*f (x n)) atTop (𝓝 0) := by
  obtain ⟨B,_,k⟩ := periodic_scalar c p
  have m := h.abs.mul_const B
  rw [abs_zero,zero_mul] at m
  exact squeeze_zero_norm (fun n => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (k _) (abs_nonneg _)) m

theorem fast_c : Continuous (fun z : Frame => fast z.1.1.1 z.1.1.2) := by
  unfold fast L
  fun_prop

variable {s : Series} {a d x : ℕ → ℝ} {z : Frame} {θ : ℝ}

theorem fast_small (s : Series) {w : ℕ → Frame} (y : Tendsto w atTop (𝓝 z)) (x : ℕ → ℝ) :
    Tendsto (fun n => (s.H n)⁻¹*
      atPhase (fast (w n).1.1.1 (w n).1.1.2) (x n)) atTop (𝓝 0) := by
  have e := s.high.inv_tendsto_atTop.norm.mul ((fast_c.tendsto _).comp y).norm
  rw [norm_zero,zero_mul] at e
  exact squeeze_zero_norm (fun n => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (at_bound _ _) (norm_nonneg _)) e

theorem Station.speed (k : Station s a d θ z) (h : Tendsto (clockAt s x) atTop (𝓝 0)) :
    Tendsto (fun n => s.speedAt d n (x n)) atTop (𝓝 (Series.factor z)) := by
  have i := k.live
  have m := k.near x h
  have w := m.fst_nhds.snd_nhds
  have u := w.add (fast_small s m (fun n => (s.p n).slow.rate*shift s d x n))
  rw [add_zero] at u
  have e := ((w.sqrt.const_mul (√2)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).div u i.ne'))
  have v : √2*√z.1.2*(1/z.1.2)=Series.factor z := by
    unfold Series.factor
    have y := Real.sqrt_pos.mpr i
    field_simp
    rw [Real.sq_sqrt i.le]
  rw [v] at e
  exact e.congr fun n => by rw [speedAt,weight,gain_eq];rfl

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.fast_small
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Station.speed
