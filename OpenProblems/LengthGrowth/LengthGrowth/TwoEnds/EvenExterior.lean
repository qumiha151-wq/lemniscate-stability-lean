import LengthGrowth.TwoEnds.EvenDrift

/-! # Uniform inversion at large frequencies and for small bounded perturbations -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge

variable {w η : ℝ} {z : ℂ} {K : E →L[ℂ] H}

theorem add_error {A : E →L[ℂ] H} {S : H →L[ℂ] E}
    (i : InvPair (evenPencil A z) S) (b : ‖S‖ ≤ 300) (h : ‖K.comp S‖ ≤ 1/2) :
    ∃ R : H →L[ℂ] E, InvPair (evenPencil (A+K) z) R ∧ ‖R‖ ≤ 1500 := by
  have v : ‖((8:ℂ) • K).comp S‖ ≤ 61/10 := by
    rw [ContinuousLinearMap.smul_comp,norm_smul,show ‖(8:ℂ)‖ = 8 by simp]
    linarith
  have c : ‖(-(1/8):ℂ)‖ ≤ 1/8 := by simp
  obtain ⟨R,m,n,t⟩ := Drift.corrected_inverse _ _ S i.1 i.2 v _ c
  have j : evenPencil (A+K) z = evenPencil A z + (-(1/8):ℂ) • ((8:ℂ) • K) := by
    rw [smul_smul,show (-(1/8):ℂ)*8 = -1 by norm_num,
      show (-1:ℂ) • K = -K from neg_one_smul ℂ K]
    unfold evenPencil
    abel
  have e := t E (ContinuousLinearMap.id ℂ E)
  simp only [ContinuousLinearMap.id_comp] at e
  rw [j]
  exact ⟨R,⟨m,n⟩,by linarith⟩

theorem uniform_even (hz : -(1/4) ≤ z.re) (hw : |w| ≤ 1/8)
    (h : ‖K‖ ≤ 1/600) :
    ∃ R : H →L[ℂ] E, InvPair (evenPencil (farEven w+K) z) R ∧ ‖R‖ ≤ 1500 := by
  obtain ⟨S,i,b,_⟩ := drift_inverse hz hw
  exact add_error i b ((K.opNorm_comp_le S).trans
    ((mul_le_mul h b (norm_nonneg S) (by norm_num)).trans (by norm_num)))

theorem high_even (hw : |w| ≤ 1/8) (h : LowerOrder K) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ z : ℂ, -(1/4) ≤ z.re → r ≤ ‖z‖ →
      ∃ R : H →L[ℂ] E, InvPair (evenPencil (farEven w+K) z) R ∧ ‖R‖ ≤ 1500 := by
  obtain ⟨B,d,h'⟩ := h
  refine ⟨(600*B)^2,sq_nonneg _,fun z hz k => ?_⟩
  obtain ⟨S,i,b,t⟩ := drift_inverse hz hw
  have j := scale_ge z
  have r : 600*B ≤ scale z := by
    apply le_of_sq_le_sq _ (zero_le_one.trans j)
    rw [scale_sq]
    linarith only [k]
  apply add_error i b
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le j)
  linarith only [r,t K B d h']

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.uniform_even
#print axioms LengthGrowth.TwoEnds.high_even
