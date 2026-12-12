import LengthGrowth.ActualFlow.RowsTerms
import LengthGrowth.ActualFlow.RowsIntegral
import LengthGrowth.ActualFlow.RowsEmbedding
import LengthGrowth.ActualFlow.RowsResolvent

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

open Matching Quarter
set_option maxHeartbeats 1300000

def defect (a : Profile) (d : D) (s : ℝ) : ℂ :=
  localPart a d s + ∫ r, (integralKernel a.k (s,r) : ℂ) * d.val 0 r ∂half

theorem defect_compact {a : Profile} (h : Localized a) : Realizable (defect a) := by
  obtain ⟨T,hT,he⟩ := kernel_compact (complex_kernel h)
  exact (local_compact h).add (integral_term
    (fun g s => ∫ r, (integralKernel a.k (s,r) : ℂ) * g r ∂half) T hT he)

theorem far_ae (d : D) (w : ℝ) :
    ⇑(farL w d) =ᵐ[half] fun s => -d.val 4 s - (5/2:ℂ) * d.val 2 s
      - 2 * d.val 0 s - w * d.val 1 s := by
  let g := -(d.val 4) - (5/2:ℂ) • d.val 2
  let f := g - (2:ℂ) • d.val 0
  change ⇑(f - (w:ℂ) • d.val 1) =ᵐ[half] _
  filter_upwards [Lp.coeFn_sub f ((w:ℂ) • d.val 1),Lp.coeFn_smul (w:ℂ) (d.val 1),
    Lp.coeFn_sub g ((2:ℂ) • d.val 0),Lp.coeFn_smul (2:ℂ) (d.val 0),
    Lp.coeFn_sub (-d.val 4) ((5/2:ℂ) • d.val 2),Lp.coeFn_smul (5/2:ℂ) (d.val 2),
    Lp.coeFn_neg (d.val 4)] with s hf h₁ hg h₀ hk h₂ h₄
  simp only [hf,Pi.sub_apply,h₁,Pi.smul_apply,smul_eq_mul,f,hg,h₀,g,hk,h₂,h₄,Pi.neg_apply]

/-- Pointwise variation on classical inputs, as an equality of representatives a.e. -/
theorem classical_action {a : Profile} (h : Localized a) {K : D →L[ℂ] H}
    (he : ∀ d : D, ⇑(K d) =ᵐ[half] defect a d)
    (v : ℝ → ℝ) (hs : ContDiff ℝ 4 v)
    (hm : ∀ i : Fin 5, MemLp (fun s => Complex.ofReal (iteratedDeriv i.val v s)) 2 half)
    (h₀ : v 0 = 0) (h₂ : deriv (deriv v) 0 = 0) :
    ⇑((farL a.w + K) (classical v hs hm h₀ h₂)) =ᵐ[half]
      fun s => Complex.ofReal (linearized a.k v s) := by
  let d := classical v hs hm h₀ h₂
  have h0 : ⇑(d.val 0) =ᵐ[half] fun s => Complex.ofReal (v s) := by
    simpa only [show (0 : Fin 5).val = 0 by rfl,iteratedDeriv_zero] using! ofRealJet_ae v hm 0
  have h1 : ⇑(d.val 1) =ᵐ[half] fun s => Complex.ofReal (deriv v s) := by
    simpa only [show (1 : Fin 5).val = 1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using! ofRealJet_ae v hm 1
  have h2 : ⇑(d.val 2) =ᵐ[half] fun s => Complex.ofReal (deriv (deriv v) s) := by
    simpa only [show (2 : Fin 5).val = 2 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using! ofRealJet_ae v hm 2
  have h4 : ⇑(d.val 4) =ᵐ[half] fun s =>
      Complex.ofReal (deriv (deriv (deriv (deriv v))) s) := by
    simpa only [show (4 : Fin 5).val = 4 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using! ofRealJet_ae v hm 4
  change ⇑(farL a.w d + K d) =ᵐ[half] _
  filter_upwards [half_pos,Lp.coeFn_add (farL a.w d) (K d),he d,far_ae d a.w,
    h0,h1,h2,h4] with s pos e ek ef e0 e1 e2 e4
  rw [e, Pi.add_apply, ef, ek, defect, localPart, real_action a.k v _ h0, e0,e1,e2,e4,
    sub_eq_iff_eq_add.mp (h.formula v s pos.le),farOperator]
  push_cast
  ring

structure Realization (a : Profile) (K : D →L[ℂ] H) : Prop where
  compact : IsCompactOperator K
  bound : OrderTwo K
  action : ∀ d : D, ⇑(K d) =ᵐ[half] defect a d
  variation : ∀ (v : ℝ → ℝ) (hs : ContDiff ℝ 4 v)
    (hm : ∀ i : Fin 5, MemLp (fun s => Complex.ofReal (iteratedDeriv i.val v s)) 2 half)
    (h₀ : v 0 = 0) (h₂ : deriv (deriv v) 0 = 0),
    ∀ᵐ s ∂half, HasDerivAt (fun t : ℝ => Complex.ofReal (B (fun r => a.k r + t * v r) s))
      (((farL a.w + K) (classical v hs hm h₀ h₂)) s) 0

theorem front_realization {a : Profile} (h : Matching.Front a) :
    ∃ K : D →L[ℂ] H, Realization a K := by
  obtain ⟨K,hK,hb,he⟩ := defect_compact h.localized
  refine ⟨K,hK,hb,he,?_⟩
  intro v hs hm h₀ h₂
  filter_upwards [classical_action h.localized he v hs hm h₀ h₂] with s es
  rw [es]
  exact (B_variation (a.smooth.1.of_le (by exact WithTop.coe_le_coe.mpr (le_top (a := (4 : ENat))))) hs h₀ s).ofReal_comp

theorem exists_compact_perturbation :
    ∃ (a : Profile) (K : D →L[ℂ] H), Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧ Realization a K := by
  obtain ⟨a,h,lo,hi,eq,e₀,e₂,_⟩ := exists_stationary_front
  obtain ⟨K,hK⟩ := front_realization h
  exact ⟨a,K,h,lo,hi,eq,e₀,e₂,hK⟩

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.exists_compact_perturbation
