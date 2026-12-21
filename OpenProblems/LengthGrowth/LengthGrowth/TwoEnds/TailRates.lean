import LengthGrowth.TwoEnds.ReferenceInverse
import LengthGrowth.ActualFlow.ScaleLoad
import LengthGrowth.ActualFlow.ScaleCoeff

/-! # Uniform rates for a growing interval and its primitive weight -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

def fast (s : ℝ) := Real.exp (-(1/128)*s)
def damp (s : ℝ) := Real.exp (-(1/256)*s)
def boost (s : ℝ) := Real.exp ((1/256)*s)

theorem fast_pos (x : ℝ) : 0 < fast x := Real.exp_pos _
theorem damp_pos (x : ℝ) : 0 < damp x := Real.exp_pos _
theorem boost_pos (x : ℝ) : 0 < boost x := Real.exp_pos _

theorem boost_damp (x : ℝ) : boost x * damp x = 1 := by
  rw [boost,damp,← Real.exp_add,show 1/256*x + -(1/256)*x = (0:ℝ) by ring,Real.exp_zero]

theorem damp_le (h : A ≤ s) : damp s ≤ damp A :=
  Real.exp_le_exp.mpr (by linarith)

theorem fast_le (h : 0 ≤ s) : fast s ≤ damp s :=
  Real.exp_le_exp.mpr (by linarith)

theorem damp_one (h : 0 ≤ s) : damp s ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem boost_fast (h : s ≤ A) : boost s * fast A ≤ damp A := by
  rw [boost,fast,← Real.exp_add,damp]
  exact Real.exp_le_exp.mpr (by linarith)

theorem absorb (A : ℝ) :
    (1+A) * Real.exp (-(1/64)*A) ≤ 128 * fast A := by
  have p : 1+A ≤ 128 * Real.exp ((1/128)*A) := by
    linarith [Real.add_one_le_exp ((1/128)*A)]
  refine (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,fast]
  congr 2
  ring

theorem damp_zero : Tendsto damp atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/256:ℝ) < 0))

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.absorb
#print axioms LengthGrowth.TwoEnds.Cut.boost_fast
#print axioms LengthGrowth.TwoEnds.Cut.damp_zero
