import BernoulliFlow.Touch

/-! # Sublevel comparison without selecting a continuous minimizing phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

variable {f : ℝ → ℝ} {a b d M : ℝ}

theorem invariant (cf : Continuous f) (ab : a≤b) (fa : f a<M)
    (h : ∀ t∈Ioo a b, f t<M → ∃ d≤0,Touch f t d) :
    f b<M := by
  by_contra! u
  let s := Icc a b ∩ {t | M≤f t}
  have k : IsCompact s := isCompact_Icc.inter_right (isClosed_le continuous_const cf)
  obtain ⟨x,hx,q⟩ := k.exists_isLeast ⟨b,⟨ab,le_rfl⟩,u⟩
  have r := no_rise_open cf hx.1.1 (fun t ht => h t
    ⟨ht.1,ht.2.trans_le hx.1.2⟩ (lt_of_not_ge (fun i =>
      ht.2.not_ge (q ⟨⟨ht.1.le,ht.2.le.trans hx.1.2⟩,i⟩))))
  exact fa.not_ge ((show M≤f x from hx.2).trans r)

theorem Touch.mul {g : ℝ → ℝ} {v : ℝ} (a0 : Touch f a d)
    (gp : ∀ x,0 ≤ g x) (dg : HasDerivAt g v a) :
    Touch (fun s => f s*g s) a (d*g a+f a*v) := by
  obtain ⟨u,r,e,h⟩ := a0
  refine ⟨fun s => u s*g s,fun s => mul_le_mul_of_nonneg_right (r s) (gp s),?_,?_⟩
  · dsimp only;rw [e]
  rw [←e]
  exact h.mul dg

end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.invariant
#print axioms BernoulliFlow.Evolution.Touch.mul
