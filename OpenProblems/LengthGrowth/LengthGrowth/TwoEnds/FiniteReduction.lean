import LengthGrowth.TwoEnds.AnalyticInverse

/-! # Finite-dimensional inversion for either graph domain -/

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

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


theorem finite_reduction (L : X →L[ℂ] H) (S : H →L[ℂ] X) (hi : InvPair L S)
    (U : V →L[ℂ] H) (N : X →L[ℂ] V) :
    (∃ R : H →L[ℂ] X, InvPair (L - U.comp N) R) ↔
      LinearMap.det (ContinuousLinearMap.id ℂ V - N.comp (S.comp U)).toLinearMap ≠ 0 := by
  let A := L - U.comp N
  let B := ContinuousLinearMap.id ℂ V - N.comp (S.comp U)
  have ls (y : H) : L (S y) = y := DFunLike.congr_fun hi.1 y
  have sl (x : X) : S (L x) = x := DFunLike.congr_fun hi.2 x
  have right (y : H) : A (S y) = y - U (N (S y)) := by
    change L (S y) - U (N (S y)) = _
    rw [ls]
  have left (x : X) : S (A x) = x - S (U (N x)) := by
    change S (L x - U (N x)) = _
    rw [map_sub,sl]
  have push (v : V) : A (S (U v)) = U (B v) := by
    change A (S (U v)) = U (v - N (S (U v)))
    rw [right,map_sub]
  have pull (x : X) : N (S (A x)) = B (N x) := by
    rw [left,map_sub]
    rfl
  rw [det_ne_iff]
  change (∃ R : H →L[ℂ] X, InvPair A R) ↔ Function.Injective B
  constructor
  · rintro ⟨R,hR⟩ v w he
    have ra (x : X) : R (A x) = x := DFunLike.congr_fun hR.2 x
    have h : S (U v) = S (U w) := by
      rw [← ra (S (U v)),push,he,← push,ra]
    change v - N (S (U v)) = w - N (S (U w)) at he
    rw [h] at he
    rw [← sub_add_cancel v (N (S (U w))),he,sub_add_cancel]
  · intro hinj
    let e := LinearEquiv.ofBijective B.toLinearMap
      ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
    let C := e.symm.toLinearMap.toContinuousLinearMap
    have bc (v : V) : B (C v) = v := e.apply_symm_apply v
    have cb (v : V) : C (B v) = v := e.symm_apply_apply v
    let R := S + (S.comp U).comp (C.comp (N.comp S))
    refine ⟨R,?_,?_⟩
    · apply ContinuousLinearMap.ext
      intro y
      change A (S y + S (U (C (N (S y))))) = y
      rw [map_add,right,push,bc,sub_add_cancel]
    · apply ContinuousLinearMap.ext
      intro x
      change S (A x) + S (U (C (N (S (A x))))) = x
      rw [pull,cb,left,sub_add_cancel]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.finite_reduction
