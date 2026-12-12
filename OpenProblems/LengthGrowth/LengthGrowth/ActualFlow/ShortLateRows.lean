import LengthGrowth.ActualFlow.ShortEnvelope

noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching RealPlanes

def LateRows (y : State) (μ : ℝ) : Prop :=
  29/100 + 6*(3/2*(|y 0|+1)*|y 0-1|) ≤ μ ∧
  29/100 + 6*(|y 0-1|+|y 3+seedW|) ≤ μ ∧
  29/100 + 6*(|y 0-1|+|y 2-1/2|) ≤ μ

variable {α : ℝ} (H : Root seedW α)
include H in
theorem late_matrix {y : State} {μ : ℝ} (h : LateRows y μ) (x : V4) :
    ‖lin y x - linear seedW x‖ ≤ ((μ-α)/6) * ‖x‖ := by
  obtain ⟨hk,hg,hf⟩ := h
  have le : α ≤ μ := by
    linarith only [H.range.2,hg,abs_nonneg (y 0-1),abs_nonneg (y 3+seedW)]
  have row (p : ℝ) (hp : 29/100 + 6*p ≤ μ) :
      p*‖x‖ ≤ ((μ-α)/6)*‖x‖ :=
    mul_le_mul_of_nonneg_right (by linarith only [hp,H.range.2]) (norm_nonneg _)
  have entry (a : ℝ) (i : Fin 4) : |a*x i| ≤ |a| * ‖x‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (coord4 x i) (abs_nonneg _)
  have e : lin y x - linear seedW x =
      ![0,-(3/2)*((y 0+1)*(y 0-1))*x 0,
        (y 0-1)*x 3+(y 3+seedW)*x 0,-((y 0-1)*x 2+(y 2-1/2)*x 0)] := by
    have A : linear seedW x =
        ![x 1,-3/2*x 0+x 2,-seedW*x 0+x 3,-1/2*x 0-x 2] := by
      apply eq4 <;> rfl
    rw [A]
    apply eq4 <;> simp [lin] <;> ring
  rw [e]
  apply le4
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr le) (by norm_num)) (norm_nonneg _)
  · change |-(3/2)*((y 0+1)*(y 0-1))*x 0| ≤ _
    apply le_trans _ (row _ hk)
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
    have b : |y 0+1| ≤ |y 0|+1 := by simpa using abs_add_le (y 0) 1
    rw [←mul_assoc (3/2:ℝ)]
    gcongr
    exact coord4 x 0
  · change |(y 0-1)*x 3+(y 3+seedW)*x 0| ≤ _
    apply le_trans _ (row _ hg)
    rw [add_mul _ _ ‖x‖]
    exact (abs_add_le _ _).trans (add_le_add (entry _ _) (entry _ _))
  · change |-((y 0-1)*x 2+(y 2-1/2)*x 0)| ≤ _
    rw [abs_neg]
    apply le_trans _ (row _ hf)
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (entry _ _) (entry _ _))

include H in
theorem late_forcing {y : State} {μ r : ℝ} (h : LateRows y μ) {x v : V4}
    (h₁ : ‖v-lin y x‖ ≤ r) {m : ℝ} (h₂ : ‖x‖ ≤ m) :
    6*‖v-linear seedW x‖ ≤ (μ-α)*m + 6*r := by
  have le : 0 ≤ μ-α := by
    linarith only [H.range.2,h.2.1,abs_nonneg (y 0-1),abs_nonneg (y 3+seedW)]
  linarith only [norm_sub_le_norm_sub_add_norm_sub v (lin y x) (linear seedW x),
    h₁,late_matrix H h x,mul_le_mul_of_nonneg_left h₂ le]

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.late_forcing
