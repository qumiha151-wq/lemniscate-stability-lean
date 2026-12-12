import LengthGrowth.ActualFlow.ScaleEndMixed
import LengthGrowth.ActualFlow.ScaleLength

/-! A single integrable majorant controls the size at zero and the
Lipschitz constant in the unknown length. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

variable {a : Profile} {L b c D : ℝ} {u v w z : ℝ → ℝ}

theorem endNorm_zero (L : ℝ) : endNorm L 0 = 0 := by simp [endNorm]

theorem endSize_nonneg (L : ℝ) (u v : ℝ → ℝ) : 0 ≤ endSize L u v := by
  unfold endSize endNorm
  positivity

theorem endDist_nonneg (L : ℝ) (u v w z : ℝ → ℝ) : 0 ≤ endDist L u v w z := by
  unfold endDist endNorm
  positivity

theorem EndSlice.zero (L : ℝ) : EndSlice L 0 0 :=
  ⟨continuousOn_const,memLp_const (0:ℝ),Eventually.of_forall fun _ => hasDerivAt_const _ _,
    hasDerivAt_const _ _,Eventually.of_forall fun _ => by simp⟩

def endTail (a : Profile) (D L : ℝ) :=
  |lengthRate a L 0 0| + D * Real.exp (-(1/128)*L)

def endBudget (a : Profile) (D L : ℝ) (u v : ℝ → ℝ) :=
  endTail a D L + D * endSize L u v

theorem endBudget_nonneg (a : Profile) (hD : 0 < D) (L : ℝ) (u v : ℝ → ℝ) :
    0 ≤ endBudget a D L u v :=
  add_nonneg (by unfold endTail; positivity) (mul_nonneg hD.le (endSize_nonneg L u v))

structure EndControl (a : Profile) (D : ℝ) : Prop where
  pos : 0 < D
  zero : ∀ {L : ℝ} {u v : ℝ → ℝ}, 2 ≤ L → EndSlice L u v →
    |lengthRate a L 0 u| ≤ endBudget a D L u v
  mixed : ∀ {L b c : ℝ} {u v w z : ℝ → ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
    EndSlice L u v → EndSlice L w z →
    |lengthRate a L b u - lengthRate a L c w| ≤
      D * endDist L u v w z + endBudget a D L w z * |b-c|

theorem end_control (h : Matching.Front a) : ∃ D, EndControl a D := by
  obtain ⟨A,B,C,hA,hB,hC,H⟩ := lengthRate_mixed h
  let D := A+B+C
  have h₁ : A ≤ D := by unfold D; linarith
  have h₂ : B ≤ D := by unfold D; linarith
  have h₃ : C ≤ D := by unfold D; linarith
  have hD := hA.trans_le h₁
  refine ⟨D,hD,?_,?_⟩
  · intro L u v hL hu
    have hz : |(0:ℝ)| ≤ 1/2 := by norm_num
    have ht := H hL hz hz hu (EndSlice.zero L)
    simp only [endDist,endNorm_zero,add_zero,sub_zero,abs_zero,mul_zero,zero_div,
      zero_mul] at ht
    have e : |lengthRate a L 0 u - lengthRate a L 0 0| ≤ D * endSize L u v :=
      ht.trans (mul_le_mul_of_nonneg_right h₁ (endSize_nonneg L u v))
    rw [endBudget,endTail]
    have hi := abs_add_le (lengthRate a L 0 u - lengthRate a L 0 0) (lengthRate a L 0 0)
    rw [sub_add_cancel] at hi
    linarith [mul_nonneg hD.le (Real.exp_pos (-(1/128)*L)).le]
  · intro L b c u v w z hL hb hc hu hw
    refine (H hL hb hc hu hw).trans (add_le_add
      (mul_le_mul_of_nonneg_right h₁ (endDist_nonneg L u v w z)) ?_)
    rw [endBudget,add_mul (endTail _ _ _)]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans
          (le_add_of_nonneg_left (abs_nonneg _))) (abs_nonneg _)
    · rw [mul_right_comm D]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h₃ (div_le_self (abs_nonneg _) (by linarith : 1 ≤ L))
          (div_nonneg (abs_nonneg _) (by linarith)) hD.le) (endSize_nonneg L w z)

theorem EndControl.lip (H : EndControl a D) (hL : 2 ≤ L) (hb : |b| ≤ 1/2)
    (hc : |c| ≤ 1/2) (hu : EndSlice L u v) :
    |lengthRate a L b u - lengthRate a L c u| ≤ endBudget a D L u v * |b-c| := by
  simpa only [endDist,sub_self,endNorm_zero,add_zero,mul_zero,zero_add]
    using H.mixed hL hb hc hu hu


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.end_control
#print axioms LengthGrowth.RotatingFront.Rows.Join.EndControl.lip
