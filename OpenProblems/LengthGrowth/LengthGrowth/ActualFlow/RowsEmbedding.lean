import LengthGrowth.ActualFlow.RowsUnique
import LengthGrowth.ActualFlow.RowsClassical
import LengthGrowth.ActualFlow.RowsDomain

/-! Injectivity of the graph projection and inclusion of classical real
functions satisfying both traces at zero. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows

theorem coord_injective : Function.Injective (coordL 0) := by
  have vanish (d : D) (z : d.val 0 = 0) : d = 0 := by
    have step (i : Fin 4) (h : d.val i.castSucc = 0) : d.val i.succ = 0 :=
      derivative_unique _ _ h (d.property.1 i)
    have h1 : d.val 1 = 0 := step 0 z
    have h2 : d.val 2 = 0 := step 1 h1
    have h3 : d.val 3 = 0 := step 2 h2
    have h4 : d.val 4 = 0 := step 3 h3
    apply Subtype.ext
    funext i
    fin_cases i
    · exact z
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  intro a b h
  apply sub_eq_zero.mp
  apply vanish
  change coordL 0 (a-b) = 0
  rw [map_sub, h, sub_self]

variable (v : ℝ → ℝ) (hs : ContDiff ℝ 4 v)
  (hm : ∀ i : Fin 5, MemLp (fun s => ((iteratedDeriv i.val v s : ℝ) : ℂ)) 2 half)
  (h₀ : v 0 = 0) (h₂ : deriv (deriv v) 0 = 0)

include hs h₀ h₂ in
theorem ofRealJet_mem : ofRealJet v hm ∈ domain := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · filter_upwards [half_pos, ofRealJet_ae v hm i.castSucc] with s hp he
    exact (ofRealJet_rep v hs hm i s hp.le).trans he.symm
  · rw [boundary, ofRealJet_rep v hs hm 0 0 le_rfl]
    change ((iteratedDeriv 0 v 0 : ℝ) : ℂ) = 0
    simp [h₀]
  · rw [boundary, ofRealJet_rep v hs hm 2 0 le_rfl]
    change ((iteratedDeriv (1+1) v 0 : ℝ) : ℂ) = 0
    rw [iteratedDeriv_succ, iteratedDeriv_one, h₂, Complex.ofReal_zero]

def classical : D :=
  ⟨ofRealJet v hm, ofRealJet_mem v hs hm h₀ h₂⟩

theorem classical_rep (i : Fin 4) (s : ℝ) (hs₀ : 0 ≤ s) :
    rep ((classical v hs hm h₀ h₂).val i.castSucc) ((classical v hs hm h₀ h₂).val i.succ) s =
      ((iteratedDeriv i.val v s : ℝ) : ℂ) :=
  ofRealJet_rep v hs hm i s hs₀

#print axioms coord_injective
#print axioms classical
#print axioms classical_rep

end LengthGrowth.RotatingFront.Rows
