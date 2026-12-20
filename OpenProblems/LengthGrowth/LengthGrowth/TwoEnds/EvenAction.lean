import LengthGrowth.TwoEnds.EvenClassical

/-! # Identifying the even realization with the derivative of the original signed equation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge Quarter Matching
variable {a : Profile}

variable {K : E →L[ℂ] H} {J : D →L[ℂ] H} {v : ℝ → ℝ}

theorem even_action (h : Matching.Front a)
    (e : ∀ d, ⇑(K d) =ᵐ[half] evenDefect a d)
    (hv : ContDiff ℝ 4 v) (m : SquareJets v) (p : deriv v 0 = 0)
    (q : deriv (deriv (deriv v)) 0 = 0) :
    ⇑((farEven a.w + K) (classicalEven hv m p q)) =ᵐ[half]
      fun s => Complex.ofReal (anchoredLinear a.k v s) := by
  let d := classicalEven hv m p q
  have h0 : ⇑(d.val 0) =ᵐ[half] fun s => Complex.ofReal (v s) := by
    simpa only [show (0 : Fin 5).val = 0 by rfl,iteratedDeriv_zero] using! ofRealJet_ae v m 0
  have h1 : ⇑(d.val 1) =ᵐ[half] fun s => Complex.ofReal (deriv v s) := by
    simpa only [show (1 : Fin 5).val = 1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using! ofRealJet_ae v m 1
  have h2 : ⇑(d.val 2) =ᵐ[half] fun s => Complex.ofReal (deriv (deriv v) s) := by
    simpa only [show (2 : Fin 5).val = 2 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using! ofRealJet_ae v m 2
  have h4 : ⇑(d.val 4) =ᵐ[half] fun s =>
      Complex.ofReal (deriv (deriv (deriv (deriv v))) s) := by
    simpa only [show (4 : Fin 5).val = 4 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using! ofRealJet_ae v m 4
  have tc : centerValue d = (v 0 : ℂ) := classical_center hv m p q
  change ⇑(farEven a.w d + K d) =ᵐ[half] _
  filter_upwards [half_pos,Lp.coeFn_add (farEven a.w d) (K d),e d,farEven_ae d a.w,
    h0,h1,h2,h4] with s pos f ek ef e0 e1 e2 e4
  rw [f,Pi.add_apply,ef,ek,evenDefect,evenLocal,volterraPart,traceColumn,tc,
    real_action a.k v _ h0,e0,e1,e2,e4,trace_correction h.origin.1,
    sub_eq_iff_eq_add.mp (h.localized.formula v s pos.le),farOperator,a.k_first]
  push_cast
  ring

theorem odd_action (h : Matching.Front a) (j : Realization a J)
    (hv : ContDiff ℝ 4 v) (m : SquareJets v) (p : v 0 = 0) (q : deriv (deriv v) 0 = 0) :
    ⇑((farL a.w + J) (classical v hv m p q)) =ᵐ[half]
      fun s => Complex.ofReal (anchoredLinear a.k v s) := by
  filter_upwards [classical_action h.localized j.action v hv m p q] with s e
  rw [e,trace_correction h.origin.1,p,mul_zero,mul_zero,sub_zero]

theorem verify_variation (a : Profile) (hv : ContDiff ℝ 4 v)
    {g : H} (e : ⇑g =ᵐ[half] fun s => Complex.ofReal (anchoredLinear a.k v s)) :
    ∀ᵐ s ∂half, HasDerivAt (fun t : ℝ => Complex.ofReal
      (anchoredB (fun r => a.k r + t * v r) s)) (g s) 0 := by
  filter_upwards [e] with s hs
  rw [hs]
  exact (anchoredB_variation
    (a.smooth.1.of_le (by exact WithTop.coe_le_coe.mpr (le_top (a := (4 : ENat))))) hv s).ofReal_comp

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.even_action
#print axioms LengthGrowth.TwoEnds.odd_action
#print axioms LengthGrowth.TwoEnds.verify_variation
