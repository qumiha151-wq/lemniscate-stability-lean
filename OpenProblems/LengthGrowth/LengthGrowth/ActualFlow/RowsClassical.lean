import LengthGrowth.ActualFlow.RowsPrimitive
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv

/-! Classical real jets as complex L² classes on the open half-line, with
their pointwise traces recovered on the entire closed half-line. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows

variable (v : ℝ → ℝ)

def ofRealJet (hm : ∀ i : Fin 5, MemLp (fun s => ((iteratedDeriv i.val v s : ℝ) : ℂ)) 2 half)
    (i : Fin 5) : H :=
  (hm i).toLp (fun s => ((iteratedDeriv i.val v s : ℝ) : ℂ))

theorem ofRealJet_ae (hm : ∀ i : Fin 5, MemLp (fun s => ((iteratedDeriv i.val v s : ℝ) : ℂ)) 2 half)
    (i : Fin 5) :
    ⇑(ofRealJet v hm i) =ᵐ[half] fun s => ((iteratedDeriv i.val v s : ℝ) : ℂ) :=
  (hm i).coeFn_toLp

theorem ofRealJet_rep (hs : ContDiff ℝ 4 v)
    (hm : ∀ i : Fin 5, MemLp (fun s => ((iteratedDeriv i.val v s : ℝ) : ℂ)) 2 half)
    (i : Fin 4) (s : ℝ) (hs₀ : 0 ≤ s) :
    rep (ofRealJet v hm i.castSucc) (ofRealJet v hm i.succ) s =
      ((iteratedDeriv i.val v s : ℝ) : ℂ) := by
  apply rep_eq _ _ (ofRealJet_ae v hm i.castSucc).symm (ofRealJet_ae v hm i.succ).symm _ s hs₀
  intro x y _ _
  have hd := hs.differentiable_iteratedDeriv i.val (by exact_mod_cast i.isLt)
  have hc := hs.continuous_iteratedDeriv (i.val + 1)
    (by exact_mod_cast (show i.val + 1 ≤ 4 from i.isLt))
  have he (r : ℝ) : HasDerivAt (fun t => ((iteratedDeriv i.val v t : ℝ) : ℂ))
      ((iteratedDeriv (i.val + 1) v r : ℝ) : ℂ) r := by
    rw [iteratedDeriv_succ]
    exact (hd r).hasDerivAt.ofReal_comp
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => he r)
    ((Complex.continuous_ofReal.comp hc).intervalIntegrable x y)).symm

#print axioms ofRealJet_ae
#print axioms ofRealJet_rep

end LengthGrowth.RotatingFront.Rows
