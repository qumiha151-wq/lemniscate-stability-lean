import SolitonClassification.Limits.CycleMoments

/-! # The sole bifurcation equation and the leading angle on each signed family -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem spin_initial (q : ℝ) : spinRate (base q)= -q • (mW^4) := by
  simp only [spinRate,base,slowTime,normal,neg_zero,zero_mul,zero_sub,one_pow,
    one_mul,mul_one,smul_mul_assoc,mul_neg,neg_smul,mul_smul_comm]
  congr 2
  ring

theorem avg_spin (q : ℝ) : avg (spinRate (base q))= -q/3 := by
  rw [spin_initial,map_smul,m_four,smul_eq_mul];ring

theorem avg_time (q : ℝ) : avg (slowTime (base q))=1 := by
  simpa [slowTime,base] using avg_const 1

theorem avg_x (q : ℝ) : avg (xRate (base q))=γ-q^2/3 := by
  have e : xRate (base q)=mW^2+q • spinRate (base q) := by
    simp [xRate,slowTime,base]
  rw [e,map_add,m_two,map_smul,avg_spin,smul_eq_mul]
  ring

theorem zero_other {z : Box} (k : rev z=z) : avg (yRate z)=0 ∧ avg (uRate z)=0 := by
  obtain ⟨_,u,v,_⟩ := rates_rev z
  rw [k] at u v
  exact ⟨odd_zero (by simpa only [neg_neg] using congrArg Neg.neg u.symm),odd_zero (by simpa only [neg_neg] using congrArg Neg.neg v.symm)⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.avg_spin
#print axioms ClosedSimilarity.Limits.Branch.avg_time
#print axioms ClosedSimilarity.Limits.Branch.avg_x
#print axioms ClosedSimilarity.Limits.Branch.zero_other
