import SolitonClassification.Limits.EulerAverages

/-! # The derivative of each power lowers the same index it restores -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Frame
variable (d : Frame)

theorem plain_atom (j k : ℕ) : Plain (d.atom 0 j k 1) := by
  rw [atom,map_one,mul_one,pow_zero,one_mul]
  exact (d.pE.power j).mul (d.py.power k)

theorem plain_right (F : Test) (j k : ℕ) :
    frozen (F*d.atom 0 j k 1)=frozen F*d.atom 0 j k 1 := by
  rw [mul_comm,(d.plain_atom j k).pull,mul_comm]

theorem term_w (j k : ℕ) :
    frozen (d.W*d.atom 0 j k 1)=(2/3:ℝ) • d.atom 1 j k 1 := by
  rw [d.plain_right,d.mean_W,smul_mul_assoc]
  simp only [atom,pow_zero,pow_one,one_mul,mul_assoc]

theorem term_j (j k : ℕ) :
    (j:ℝ) • frozen (d.dE*d.atom 0 (j-1) k 1)=
      (j:ℝ) • ((2/3:ℝ) • d.atom 1 j k 1) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one,d.plain_right,d.mean_E,smul_mul_assoc]
    simp only [atom,pow_zero,one_mul,pow_succ',mul_assoc]

theorem term_k (j k : ℕ) :
    (k:ℝ) • frozen (d.dy*d.atom 0 j (k-1) 1)=
      (k:ℝ) • ((2/3:ℝ) • d.atom 1 j k 1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one,d.plain_right,d.mean_y,smul_mul_assoc]
    simp only [atom,pow_zero,one_mul,pow_succ']
    congr 2
    ring

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.term_j
#print axioms ClosedSimilarity.Limits.Exponential.Frame.term_k
