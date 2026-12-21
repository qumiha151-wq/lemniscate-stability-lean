import LengthGrowth.TwoEnds.ArmModel

/-! # Classical action without a boundary constraint on either half-line -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

open Quarter Matching

theorem farJet_ae (d : Jet) (w : ℝ) :
    ⇑(farJet w d) =ᵐ[half] fun s => -d 4 s - (5/2:ℂ) * d 2 s
      - 2 * d 0 s - w * d 1 s := by
  let g := -(d 4) - (5/2:ℂ) • d 2
  let f := g - (2:ℂ) • d 0
  change ⇑(f - (w:ℂ) • d 1) =ᵐ[half] _
  filter_upwards [Lp.coeFn_sub f ((w:ℂ) • d 1),Lp.coeFn_smul (w:ℂ) (d 1),
    Lp.coeFn_sub g ((2:ℂ) • d 0),Lp.coeFn_smul (2:ℂ) (d 0),
    Lp.coeFn_sub (-d 4) ((5/2:ℂ) • d 2),Lp.coeFn_smul (5/2:ℂ) (d 2),
    Lp.coeFn_neg (d 4)] with s hf h₁ hg h₀ hk h₂ h₄
  simp only [hf,Pi.sub_apply,h₁,Pi.smul_apply,smul_eq_mul,f,hg,h₀,g,hk,h₂,h₄,Pi.neg_apply]


theorem ArmModel.action (M : ArmModel a) (h : Matching.Front a) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 4 v) (m : SquareJets v) :
    ⇑(M.op (ofRealJet v m)) =ᵐ[half] fun s => Complex.ofReal (anchoredLinear a.k v s) := by
  let d := ofRealJet v m
  have h0 : ⇑(d 0) =ᵐ[half] fun s => Complex.ofReal (v s) := by
    simpa only [show (0 : Fin 5).val = 0 by rfl,iteratedDeriv_zero] using! ofRealJet_ae v m 0
  have h1 : ⇑(d 1) =ᵐ[half] fun s => Complex.ofReal (deriv v s) := by
    simpa only [show (1 : Fin 5).val = 1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using! ofRealJet_ae v m 1
  have h2 : ⇑(d 2) =ᵐ[half] fun s => Complex.ofReal (deriv (deriv v) s) := by
    simpa only [show (2 : Fin 5).val = 2 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using! ofRealJet_ae v m 2
  have h4 : ⇑(d 4) =ᵐ[half] fun s =>
      Complex.ofReal (deriv (deriv (deriv (deriv v))) s) := by
    simpa only [show (4 : Fin 5).val = 4 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using! ofRealJet_ae v m 4
  have tc : tag (lowJet d) = (v 0 : ℂ) := by
    change boundary (ofRealJet v m) 0 = _
    rw [boundary,ofRealJet_rep v hv m 0 0 le_rfl]
    simp
  have t (s : ℝ) : armDefect a (lowJet d) s =
      (c₂ (profileState a s) : ℂ) * d 2 s + (c₁ (profileState a s) : ℂ) * d 1 s +
        (c₀ (profileState a s) : ℂ) * d 0 s + volterraPart a (d 0) s +
        (a.p s : ℂ) * (Complex.ofReal (-a.p 0) * tag (lowJet d)) := rfl
  change ⇑(farJet a.w d + M.T (lowJet d)) =ᵐ[half] _
  filter_upwards [half_pos,Lp.coeFn_add (farJet a.w d) (M.T (lowJet d)),
    M.formula (lowJet d),farJet_ae d a.w,h0,h1,h2,h4] with s pos f ek ef e0 e1 e2 e4
  rw [f,Pi.add_apply,ef,ek,t,volterraPart,tc,real_action a.k v _ h0,e0,e1,e2,e4,
    trace_correction h.origin.1,sub_eq_iff_eq_add.mp (h.localized.formula v s pos.le),
    farOperator,a.k_first]
  push_cast
  ring

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.farJet_ae
#print axioms LengthGrowth.TwoEnds.ArmModel.action
