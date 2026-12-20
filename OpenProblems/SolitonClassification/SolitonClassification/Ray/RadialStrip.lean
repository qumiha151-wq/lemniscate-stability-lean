import SolitonClassification.Ray.ConeMonotone

/-! # Closing the long-interval estimate by first contact -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

/-- Only the sum of the three cyclic coordinates is constrained on the interval. -/
structure Strip (x : Shot) (L R q : ℝ) : Prop where
  start : 1000 ≤ L
  order : L ≤ R
  positive : 0 < q
  size : q ≤ 1/10^12
  initial : (x.jet L).W ≤ q^2/10^6
  stay : ∀ s ∈ Icc L R, |(x.jet s).u| ≤ 2*q

namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem restrict {r : ℝ} (i : r ∈ Icc L R) : Strip x L r q :=
  ⟨h.start,i.1,h.positive,h.size,h.initial,fun t ht => h.stay t ⟨ht.1,ht.2.trans i.2⟩⟩

theorem A_bound {r : ℝ} (i : r ∈ Icc L R) : (x.jet r).A ≤ 4*q^2 := by
  have w := pow_le_pow_left₀ (abs_nonneg _) (h.stay r i) 2
  rw [sq_abs] at w
  unfold Jet.A
  linarith only [w]

theorem within : ∀ r ∈ Icc L R, (x.jet r).Within := by
  have p := h.start
  have b : 9*q^2 < (1/10^9)^2 := by
    linarith only [pow_le_pow_left₀ h.positive.le h.size 2]
  have c : ContinuousOn (fun r => (x.jet r).W) (Icc L R) := by
    intro r hr
    exact (x.motion (by linarith [hr.1] : 0 < r)).dW.continuousAt.continuousWithinAt
  have close := fence c (show (x.jet L).W < (1/10^9)^2 by
    linarith only [h.initial,b,sq_nonneg q]) (by
      intro t ht e
      linarith only [Jet.full_bound (x := x) p ht.1 e,h.initial,h.A_bound ht,b,sq_nonneg q])
  exact fun r hr => (close r hr).le

theorem bound {r : ℝ} (i : r ∈ Icc L R) : (x.jet r).W ≤ 9*q^2 := by
  linarith only [Jet.full_bound h.start i.1 (h.restrict i).within,h.initial,
    h.A_bound i,sq_nonneg q]

theorem region {r : ℝ} (i : r ∈ Icc L R) : (x.jet r).Local (slow r) :=
  (h.within r i).local_at (h.start.trans i.1)

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Strip.within
#print axioms ClosedSimilarity.Limits.Ray.Strip.bound
