import SolitonClassification.Counting.TurnIdentification

/-! # Bookkeeping between real phases and the slow clock -/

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

def waves (m : ℕ) := (m:ℝ)*cycle

theorem waves_pos {m : ℕ} (i : 0<m) : 0<waves m :=
  mul_pos (by exact_mod_cast i) cycle_pos

@[simp] theorem waves_add (m n : ℕ) : waves (m+n)=waves m+waves n := by
  simp [waves,add_mul]

variable (p : Profile)

theorem time_strict : StrictMono (windowTime p) := by
  intro x y h
  unfold windowTime
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h (by positivity)) (inv_pos.mpr p.Hp)

@[simp] theorem time_zero : windowTime p 0=0 := by simp [windowTime]

theorem time_add (x y : ℝ) : windowTime p (x+y)=windowTime p x+windowTime p y := by
  unfold windowTime;ring

theorem time_sub (x y : ℝ) : windowTime p (x-y)=windowTime p x-windowTime p y := by
  unfold windowTime;ring

theorem time_mul (x y : ℝ) : windowTime p (x*y)=x*windowTime p y := by
  unfold windowTime;ring

theorem time_waves (m : ℕ) : windowTime p (waves m)=Cycles.duration p m := by
  rw [waves,time_mul,window_step,Cycles.duration]

def clockAt (s : Series) (x : ℕ → ℝ) (n : ℕ) := windowTime (s.p n) (x n)

theorem slow_factor (s : Series) (x : ℕ → ℝ) (n : ℕ) :
    s.H n*clockAt s x n=x n*√2 := by
  rw [H,clockAt,windowTime,←mul_assoc,mul_inv_cancel₀ (s.p n).Hp.ne',one_mul]

theorem time_small (s : Series) (x : ℝ) :
    Tendsto (fun n => windowTime (s.p n) x) atTop (𝓝 0) := by
  simpa only [zero_mul] using! s.high.inv_tendsto_atTop.mul_const (x*√2)

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.time_strict
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.time_waves
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.slow_factor
