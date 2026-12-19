import SolitonClassification.Limits.PassageCenters

/-! # Endpoints and values on every marked diameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem passage (h : c∈centers Y W) :
    spanAt W c=Ioo (leftEnd W c) (rightEnd W c) ∧
    ∀ t∈Icc (leftEnd W c) (rightEnd W c),
      Y t=(↑(γ*(t-c)):ℂ)*axis W c ∧
      W t=((γ/3*(halfSpan W c^2-(t-c)^2):ℝ):ℂ)*axis W c := by
  obtain ⟨x,r,p,i,f⟩ := a.diameter a.origin h.2
  have hy := f c (Ioo_subset_Icc_self (i ▸ start h.2))
  have k := hy.1.symm.trans h.1
  rw [mul_eq_zero,Complex.ofReal_eq_zero,mul_eq_zero] at k
  have u : axis W c≠0 := by rw [←norm_pos_iff,axis_unit h.2];norm_num
  have j := sub_eq_zero.mp ((k.resolve_right u).resolve_left γ_pos.ne')
  subst x
  have v := congrArg norm hy.2
  rw [norm_mul,axis_unit h.2,mul_one,Complex.norm_real,Real.norm_eq_abs,sub_self,
    zero_pow (by decide : (2:ℕ)≠0),sub_zero,abs_of_pos (by have := γ_pos;positivity)] at v
  have e : halfSpan W c = r := by
    rw [halfSpan,div_eq_iff omega0_pos.ne']
    apply (sq_eq_sq₀ (radius_pos h.2).le (mul_pos p omega0_pos).le).mp
    rw [radius_sq,v,←freq,mul_pow];ring
  rw [leftEnd,rightEnd,e]
  exact ⟨i,f⟩

theorem endpoints (h : c∈centers Y W) :
    Y (leftEnd W c) = -((amplitude W c:ℂ)*axis W c) ∧
    Y (rightEnd W c) = (amplitude W c:ℂ)*axis W c ∧
    W (leftEnd W c)=0 ∧ W (rightEnd W c)=0 := by
  have k : leftEnd W c ≤ rightEnd W c := by
    unfold leftEnd rightEnd;linarith [positive h]
  have f := (a.passage h).2 _ (left_mem_Icc.mpr k)
  have g := (a.passage h).2 _ (right_mem_Icc.mpr k)
  rw [f.1,g.1,f.2,g.2,leftEnd,rightEnd,amplitude]
  push_cast
  refine ⟨by ring,by ring,by ring,by ring⟩

theorem unique (h : c∈centers Y W) (k : d∈centers Y W) (i : d∈spanAt W c) : d=c :=
  (a.through h.2).unique ⟨i,k⟩ ⟨start h.2,h⟩

theorem contains (h : 0<‖W s‖) : ∃ c∈centers Y W, s∈spanAt W c := by
  obtain ⟨c,⟨i,j⟩,_⟩ := a.through h
  have eq : spanAt W s=spanAt W c := connectedComponentIn_eq i
  exact ⟨c,j,eq ▸ start h⟩

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.passage
#print axioms ClosedSimilarity.Limits.Chain.endpoints
#print axioms ClosedSimilarity.Limits.Chain.unique
#print axioms ClosedSimilarity.Limits.Chain.contains
