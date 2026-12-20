import LengthGrowth.TwoEnds.EvenDefect
import LengthGrowth.TwoEnds.SignedFlux

/-! # Embedding even classical data with the point trace retained -/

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

def SquareJets (v : ℝ → ℝ) : Prop :=
  ∀ i : Fin 5, MemLp (fun s => Complex.ofReal (iteratedDeriv i.val v s)) 2 half

variable {v : ℝ → ℝ}

theorem evenJet_mem (hv : ContDiff ℝ 4 v) (m : SquareJets v)
    (p : deriv v 0 = 0) (q : deriv (deriv (deriv v)) 0 = 0) :
    ofRealJet v m ∈ evenDomain := by
  refine ⟨fun i => ?_,?_,?_⟩
  · filter_upwards [half_pos,ofRealJet_ae v m i.castSucc] with s hs he
    exact (ofRealJet_rep v hv m i s hs.le).trans he.symm
  · rw [boundary,ofRealJet_rep v hv m 1 0 le_rfl]
    change Complex.ofReal (iteratedDeriv 1 v 0) = 0
    rw [iteratedDeriv_one,p,Complex.ofReal_zero]
  · rw [boundary,ofRealJet_rep v hv m 3 0 le_rfl]
    change Complex.ofReal (iteratedDeriv 3 v 0) = 0
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,q,Complex.ofReal_zero]

def classicalEven (hv : ContDiff ℝ 4 v) (m : SquareJets v)
    (p : deriv v 0 = 0) (q : deriv (deriv (deriv v)) 0 = 0) : E :=
  ⟨ofRealJet v m,evenJet_mem hv m p q⟩

theorem classical_center (hv : ContDiff ℝ 4 v) (m : SquareJets v)
    (p : deriv v 0 = 0) (q : deriv (deriv (deriv v)) 0 = 0) :
    centerValue (classicalEven hv m p q) = (v 0 : ℂ) := by
  rw [centerValue_eq]
  change boundary (ofRealJet v m) 0 = _
  rw [boundary,ofRealJet_rep v hv m 0 0 le_rfl]
  simp

theorem farEven_ae (d : E) (w : ℝ) :
    ⇑(farEven w d) =ᵐ[half] fun s => -d.val 4 s - (5/2:ℂ) * d.val 2 s
      - 2 * d.val 0 s - w * d.val 1 s := by
  let g := -(d.val 4) - (5/2:ℂ) • d.val 2
  let f := g - (2:ℂ) • d.val 0
  change ⇑(f - (w:ℂ) • d.val 1) =ᵐ[half] _
  filter_upwards [Lp.coeFn_sub f ((w:ℂ) • d.val 1),Lp.coeFn_smul (w:ℂ) (d.val 1),
    Lp.coeFn_sub g ((2:ℂ) • d.val 0),Lp.coeFn_smul (2:ℂ) (d.val 0),
    Lp.coeFn_sub (-d.val 4) ((5/2:ℂ) • d.val 2),Lp.coeFn_smul (5/2:ℂ) (d.val 2),
    Lp.coeFn_neg (d.val 4)] with s hf h₁ hg h₀ hk h₂ h₄
  simp only [hf,Pi.sub_apply,h₁,Pi.smul_apply,smul_eq_mul,f,hg,h₀,g,hk,h₂,h₄,Pi.neg_apply]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.evenJet_mem
#print axioms LengthGrowth.TwoEnds.classical_center
#print axioms LengthGrowth.TwoEnds.farEven_ae
