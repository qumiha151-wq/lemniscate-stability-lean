import SolitonClassification.Mirror.ForbiddenStripe

/-! # Any nontrivial rotation has a multiple in a fixed closed semicircle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem multiples {x : ℝ} (i : 0<x) (b : x≤1) :
    ∃ m : ℕ, (m:ℝ)*x∈band := by
  refine ⟨⌈(1/2)/x⌉₊,(div_le_iff₀ i).mp (Nat.le_ceil _),?_⟩
  have v := Nat.ceil_lt_add_one (show 0≤(1/2)/x by positivity)
  have e := mul_lt_mul_of_pos_right v i
  rw [add_mul,div_mul_cancel₀ _ i.ne',one_mul] at e
  linarith

theorem rotation_escape {a y ε : ℝ} (h : Axis a) (u : ∀ x∈band, ε≤|1-stripe a x|)
    (v : ∀ m : ℕ, |1-stripe a (m*y)|<ε) : ∃ n : ℤ, y=n*2 := by
  obtain ⟨n,b,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ)<2) y (-1)
  rw [zsmul_eq_mul] at b
  let x := y-n*2
  have w : |x|≤1 := abs_le.mpr ⟨b.1,by unfold x;linarith [b.2]⟩
  by_cases i : x=0
  · exact ⟨n,sub_eq_zero.mp i⟩
  obtain ⟨m,j⟩ := multiples (abs_pos.mpr i) w
  have d : stripe a (m*|x|)=stripe a (m*y) := by
    have t : stripe a (m*|x|)=stripe a (m*x) := by
      rcases le_total 0 x with p|p
      · rw [abs_of_nonneg p]
      rw [abs_of_nonpos p,mul_neg,stripe_even h.1]
    rw [t,←(stripe_repeat h.1).int_mul ((m:ℤ)*n) ((m:ℝ)*x)]
    push_cast
    congr 1
    unfold x
    ring
  have e := u _ j
  rw [d] at e
  exact (e.not_gt (v m)).elim

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.rotation_escape
