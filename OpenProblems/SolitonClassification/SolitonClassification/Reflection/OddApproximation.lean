import SolitonClassification.Reflection.PrescribedHeading

/-! # Nearest odd denominators with automatically reduced turning number -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def turns (d : ℝ) (j : ℕ) := ⌊(j:ℝ)^2/(-d)/2⌋₊
def copies (d : ℝ) (j : ℕ) := 2*turns d j+1

theorem copies_pos (d : ℝ) (j : ℕ) : 0<copies d j := Nat.succ_pos _
theorem coprime (d : ℝ) (j : ℕ) : Nat.Coprime (turns d j) (copies d j) := by
  simp [copies]

variable {d : ℝ} (h : d<0)
include h

theorem nearest (j : ℕ) : |(copies d j:ℝ)-(j:ℝ)^2/(-d)|≤1 := by
  have := neg_pos.mpr h
  have k : 0≤(j:ℝ)^2/(-d)/2 := by positivity
  rw [copies,turns,abs_le];push_cast
  constructor <;> linarith [Nat.floor_le k,Nat.lt_floor_add_one ((j:ℝ)^2/(-d)/2)]

theorem turns_large : Tendsto (turns d) atTop atTop := by
  have g := (tendsto_pow_atTop (α:=ℝ) (by decide : (2:ℕ)≠0)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have w := (g.atTop_div_const (neg_pos.mpr h)).atTop_div_const (by norm_num : (0:ℝ)<2)
  apply tendsto_atTop.2
  intro n
  filter_upwards [w.eventually (eventually_ge_atTop (n:ℝ))] with j b
  exact Nat.le_floor b

theorem copies_large : Tendsto (copies d) atTop atTop := by
  apply tendsto_atTop_mono (f:=turns d)
  · intro j; unfold copies;omega
  exact turns_large h

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.coprime
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.nearest
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.copies_large
