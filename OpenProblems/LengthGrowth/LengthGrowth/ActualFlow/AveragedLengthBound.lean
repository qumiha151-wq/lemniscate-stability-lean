import LengthGrowth.ActualFlow.CriticalDensitySubpower

/-! Scalar transfer from the differential estimates for averaged length
and bending to a power bound. The geometric averaging estimates are inputs. -/
noncomputable section
open Set
namespace LengthGrowth.Averaged

private theorem young_rate {L P q D C T : ℝ}
    (hT : 0<T) (c : 0≤C) (hp : 0≤P) (hl : L≤P) (hq : 0≤q) (hd : 0≤D) :
    C * Real.sqrt (L*q*D/T) ≤ C^2*q*D + P/T/4 := by
  have hh : L*q*D/T ≤ P/T*(q*D) := by
    rw [div_mul_eq_mul_div,←mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hq) hd) hT.le
  have b := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) c
  rw [Real.sqrt_mul (by positivity : 0≤P/T)] at b
  apply b.trans
  have sq := sq_nonneg (C * Real.sqrt (q*D)-Real.sqrt (P/T)/2)
  rw [sub_sq,mul_pow,div_pow,Real.sq_sqrt (by positivity : 0≤q*D),
    Real.sq_sqrt (by positivity : 0≤P/T)] at sq
  linarith only [sq]

/-- At a fixed horizon T, q represents the spatial scale to the power 2−β.
K is the length with a cutoff, H the averaged energy, and D the weighted
dissipation. No time derivative of D is required. -/
theorem length_on_slab {T q C M : ℝ} (ht : 0<T) (hq : 0≤q) (hc : 0≤C) (hm : 0≤M)
    (L K H D : ℝ → ℝ)
    (lc : ContinuousOn L (Icc 0 T)) (kc : ContinuousOn K (Icc 0 T))
    (ec : ContinuousOn H (Icc 0 T))
    (ln : ∀ t ∈ Icc 0 T, 0≤L t)
    (en : ∀ t ∈ Icc 0 T, 0≤H t)
    (init : H 0≤M) (low : K 0≤L 0)
    (miss : ∀ t ∈ Icc 0 T, L t≤K t+C*q*M)
    (rates : ∀ t ∈ Ioo 0 T, ∃ k h : ℝ, HasDerivAt K k t ∧ HasDerivAt H h t ∧
      0≤D t ∧ h≤-(D t)/4 ∧ k≤C*q*D t+C*Real.sqrt (L t*q*D t/T)) :
    ∀ t ∈ Icc 0 T, L t≤2*L 0+2*(C+4*(C+C^2))*q*M := by
  have z : (0:ℝ)∈Icc 0 T := ⟨le_rfl,ht.le⟩
  obtain ⟨s,hs,mx⟩ := isCompact_Icc.exists_isMaxOn ⟨0,z⟩ lc
  have pos := ln s hs
  let A := 4*(C+C^2)*q
  have ap : 0≤A := by unfold A; positivity
  let B := L s/T/4
  have bp : 0≤B := by unfold B; positivity
  let W := fun t => K t+A*H t-B*t
  have wc : ContinuousOn W (Icc 0 T) :=
    (kc.add (ec.const_mul A)).sub (continuousOn_id.const_mul B)
  have neg (t : ℝ) (h : t∈Ioo 0 T) : ∃ v : ℝ, HasDerivAt W v t ∧ v≤0 := by
    obtain ⟨k,u,dk,du,dd,de,dl⟩ := rates t h
    have dy := young_rate ht hc pos (mx (Ioo_subset_Icc_self h)) hq dd
    have bound := mul_le_mul_of_nonneg_left de ap
    refine ⟨_,((dk.add (du.const_mul A)).sub ((hasDerivAt_id' t).const_mul B)),?_⟩
    dsimp only [A,B] at bound ⊢
    linarith only [dy,dl,bound]
  have dec : AntitoneOn W (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) wc
    · rw [interior_Icc]
      intro t h
      obtain ⟨_,dv,_⟩ := neg t h
      exact dv.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t h
      obtain ⟨v,dv,hv⟩ := neg t h
      exact dv.deriv.le.trans hv
  have endpt := dec z hs hs.1
  have tax : B*s ≤ L s/4 := by
    apply (mul_le_mul_of_nonneg_left hs.2 bp).trans
    unfold B
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ ht.ne']
  have start := mul_le_mul_of_nonneg_left init ap
  have finish := mul_nonneg ap (en s hs)
  have profit : 0≤C*q*M := by positivity
  have income : 0≤A*M := by positivity
  intro t h
  apply (mx h).trans
  dsimp only [W,A] at endpt start finish income
  linarith only [endpt,tax,start,finish,low,miss s hs,ln 0 z,profit,income]

end LengthGrowth.Averaged
#print axioms LengthGrowth.Averaged.length_on_slab
