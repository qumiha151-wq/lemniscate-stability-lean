import SolitonClassification.Ray.StressEntry

/-! # Integrated angle control with exponentially small interior oscillation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem envelope_diff {f g : ℝ → ℝ} {a b : ℝ} (p : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ v w, HasDerivAt f v t ∧ HasDerivAt g w t ∧ |v| ≤ w) :
    |f b - f a| ≤ g b - g a := by
  rw [abs_le]
  constructor
  · have d := rises (f := fun t => f t + g t) p (by
      intro t ht
      obtain ⟨v,w,l,i,y⟩ := h t ht
      exact ⟨_,l.add i,by linarith only [(abs_le.mp y).1]⟩)
    linarith only [d]
  · have d := falls (f := fun t => f t - g t) p (by
      intro t ht
      obtain ⟨v,w,l,i,y⟩ := h t ht
      exact ⟨_,l.sub i,sub_nonpos.mpr (abs_le.mp y).2⟩)
    linarith only [d]

theorem Shot.dangle (x : Shot) {r : ℝ} (p : 0 < r) :
    HasDerivAt (fun t => x.θ (t^3)) (rate r * (x.jet r).a) r := by
  convert (x.turn (r^3)).comp r ((hasDerivAt_id' r).pow 3) using 1 <;> try rfl
  simp [Shot.jet,rate]
  field_simp

namespace Strip

variable {x : Shot} {L R q : ℝ} (h : Strip x L R q)

include h

theorem angle {s t : ℝ} (l : L ≤ s) (o : s ≤ t) (b : t ≤ R) :
    |x.θ (t^3) - x.θ (s^3)| ≤ 15*q*(fade L s + fade t R) := by
  have n := h.positive
  have m := envelope_diff (f := fun r => x.θ (r^3))
    (g := fun r => 15*q*(fade r R - fade L r)) o (by
      intro r hr
      have i : r ∈ Icc L R := ⟨l.trans hr.1,hr.2.trans b⟩
      have p : 0 < r := by linarith [h.start,i.1]
      refine ⟨_,_,x.dangle p,((fade_left r R).sub (fade_right L r)).const_mul (15*q),?_⟩
      have v : 0 ≤ rate r := by unfold rate; positivity
      rw [abs_mul,abs_of_nonneg v]
      have z := mul_le_mul_of_nonneg_left (h.coordinate i (x.jet r).parts.1) v
      unfold rate at *
      linarith only [z])
  linarith only [m, mul_pos n (fade_pos L t),mul_pos n (fade_pos s R)]

end Strip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.dangle
#print axioms ClosedSimilarity.Limits.Ray.Strip.angle
