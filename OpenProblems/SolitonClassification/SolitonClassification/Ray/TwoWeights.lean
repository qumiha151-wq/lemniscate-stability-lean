import SolitonClassification.Ray.RayWeights

/-! # Exponential transport of the two signed forms in opposite directions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem backward {r : ℝ} (i : r ∈ Icc L R) : (x.jet r).P ≤ (x.jet R).P * fade r R ^ 2 := by
  have m := rises (f := fun t => (x.jet t).P * fade r t ^ 2) i.2 (by
    intro t ht
    have g : 0 < t := by linarith [h.start,i.1,ht.1]
    have s := x.motion g
    refine ⟨_,(s.dA.sub (s.dZ.div_const 10000)).mul ((fade_right r t).pow 2),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply,rate]
    have i := mul_le_mul_of_nonneg_right (h.region (show t ∈ Icc L R from ⟨i.1.trans ht.1,ht.2⟩)).P_rate
      (by positivity : 0 ≤ 3*t^3*fade r t^2)
    unfold Jet.P at *
    linarith only [i])
  simpa using m

theorem forward : (x.jet R).J ≤ (x.jet L).J * fade L R ^ 2 := by
  have m := falls (f := fun t => (x.jet t).J * fade t R ^ 2) h.order (by
    intro t ht
    have g : 0 < t := by linarith [h.start,ht.1]
    have s := x.motion g
    refine ⟨_,(s.dZ.sub (s.dA.div_const 10000)).mul ((fade_left t R).pow 2),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.sub_apply,rate]
    have i := mul_le_mul_of_nonneg_right (h.region ht).J_rate
      (by positivity : 0 ≤ 3*t^3*fade t R^2)
    unfold Jet.J at *
    linarith only [i])
  simpa using m

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Strip.backward
#print axioms ClosedSimilarity.Limits.Ray.Strip.forward
