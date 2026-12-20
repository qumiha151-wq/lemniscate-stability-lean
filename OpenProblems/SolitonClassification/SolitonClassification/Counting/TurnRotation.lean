import SolitonClassification.Counting.StripCompactness

/-! # Rounding a positive turn produces many waves and a full rotation -/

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

def turnAngle (σ : ℝ) (k : ℕ) := σ*(k*(2*π))
def jump (N : ℕ) (M : ℕ → ℕ) (k : ℕ) (n : ℕ) := advance N (M n) k

theorem spin_turn {σ : ℝ} (s : Sign σ) (k : ℕ) : spin (turnAngle σ k)=1 := by
  have a := cos_add_nat_mul_two_pi 0 k
  have b := sin_add_nat_mul_two_pi 0 k
  simp only [zero_add,cos_zero,sin_zero] at a b
  rcases s with rfl|rfl <;> simp [turnAngle,spin_eq,a,b]

theorem elapsed_many {s : Series} {m : ℕ → ℕ} {T : ℝ} (i : 0<T)
    (h : Tendsto (elapsedWaves s m) atTop (𝓝 T)) : s.Many m T := by
  have g : Tendsto (clockAt s (fun n => waves (m n))) atTop (𝓝 T) :=
    h.congr fun n => (time_waves _ _).symm
  have y := (large_phase i g).atTop_div_const cycle_pos
  refine ⟨(tendsto_natCast_atTop_iff (R:=ℝ)).mp ?_,h⟩
  exact y.congr fun n => mul_div_cancel_right₀ _ cycle_pos.ne'

variable {s : Series} {σ t : ℝ} {N k r : ℕ} {M : ℕ → ℕ}

theorem Turns.round_many (c : Turns s σ t N M) (u : k<N) (v : 0<k) :
    s.Many (jump N M k) (elapsedAt (2*(2*k)) t) := by
  rw [full_turn_time]
  exact elapsed_many (mul_pos (by exact_mod_cast v) (turn_positive t)) (c.round_limit u)

theorem Turns.closes (c : Turns s σ t N M) (k : ℕ)
    (h : ∀ n, residue N (M n) k=r) :
    s.Closes (jump N M k) (fun _ => turnAngle σ k) N r := by
  filter_upwards [c.winding] with n y
  exact ⟨M n,k,c.runs n,by rw [jump,exact_advance _ _ _ c.positive,h],
    by rw [y,turnAngle];ring⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.spin_turn
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.elapsed_many
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Turns.closes
