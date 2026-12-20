import SolitonClassification.Reflection.ClosingAngles

/-! # Scalar reflection with affine increments on the real line -/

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

namespace Glue

def fold (s : ℝ) := toIcoMod (show (0:ℝ)<2 by norm_num) (-1) s

theorem range (s : ℝ) : fold s∈Ico (-1:ℝ) 1 := by
  simpa only [show (-1:ℝ)+2=1 by norm_num] using! toIcoMod_mem_Ico (show (0:ℝ)<2 by norm_num) (-1) s

theorem fixed {s : ℝ} (p : s∈Ico (-1:ℝ) 1) : fold s=s := by
  apply (toIcoMod_eq_self _).mpr
  simpa only [show (-1:ℝ)+2=1 by norm_num] using! p

theorem move (s : ℝ) (n : ℤ) : fold (s+n • (2:ℝ))=fold s :=
  toIcoMod_add_zsmul _ _ _ _

def lift (f : ℝ → ℝ) (a c s : ℝ) :=
  (if fold s<0 then a*f (-fold s) else f (fold s))+(s-fold s)*c

structure Matches (g f : ℝ → ℝ) (a c : ℝ) : Prop where
  agrees : EqOn g f (Icc 0 1)
  parity : ∀ s∈Icc (0:ℝ) 1, g (-s)=a*f s
  shift : ∀ (s : ℝ) (n : ℤ), g (s+n • (2:ℝ))=g s+(n • (2:ℝ))*c

variable {f : ℝ → ℝ} {a c : ℝ}

theorem match_lift (b : a*f 0=f 0) (e : a*f 1+2*c=f 1) :
    Matches (lift f a c) f a c := by
  constructor
  · intro s h
    rcases eq_or_lt_of_le h.2 with rfl|i
    · have k : fold 1= -1 := by
        rw [show (1:ℝ)= -1+(1:ℤ) • (2:ℝ) by norm_num,move,fixed (by norm_num)]
        norm_num
      rw [lift,k,if_pos (by norm_num),neg_neg,show (1:ℝ)- -1=2 by norm_num,e]
    rw [lift,fixed ⟨by linarith [h.1],i⟩,if_neg h.1.not_gt,sub_self,zero_mul,add_zero]
  · intro s h
    rw [lift,fixed (s:=-s) ⟨by linarith [h.2],by linarith [h.1]⟩,sub_self,zero_mul,add_zero]
    rcases eq_or_lt_of_le h.1 with rfl|i
    · simp [b]
    rw [if_pos (by linarith),neg_neg]
  intro s n
  rw [lift,move,lift]
  ring

end Glue

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Glue.match_lift
