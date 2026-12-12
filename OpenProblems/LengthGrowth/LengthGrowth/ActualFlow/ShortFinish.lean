import LengthGrowth.ActualFlow.ShortRaw
import LengthGrowth.ActualFlow.ShortHalf
noncomputable section
open Real Set Polynomial
namespace LengthGrowth.RotatingFront.Short.Packed
open Matching Tail Signed

namespace Raw

def first (r : Raw) : Prop :=
  (∀ k, (r.y k).headD 0 = startY k) ∧ (∀ j k, (r.w j k).headD 0 = startW j k)
def last (r : Raw) : Prop :=
  (∀ k, (r.y k).sum = stopY k) ∧ (∀ j k, (r.w j k).sum = stopW j k)
def join (p q : Raw) : Prop :=
  (∀ k, (p.y k).sum = (q.y k).headD 0) ∧
    (∀ j k, (p.w j k).sum = (q.w j k).headD 0)

instance (r : Raw) : Decidable r.first := by unfold first; infer_instance
instance (r : Raw) : Decidable r.last := by unfold last; infer_instance
instance (p q : Raw) : Decidable (p.join q) := by unfold join; infer_instance

theorem join_meets {p q : Raw} (h : p.join q) : p.panel.Meets q.panel := by
  constructor
  · funext k
    exact (decode_eval_one _).trans ((h.1 k).trans (decode_eval_zero _).symm)
  · intro j
    funext k
    exact (decode_eval_one _).trans ((h.2 j k).trans (decode_eval_zero _).symm)

/-- All inputs to the spatial existence theorem are now finite list
checks, including the joins and the position of the positive zero. -/
theorem finish (p : ℕ → Raw) (valid : ∀ i, i < 64 → (p i).Valid i)
    (glue : ∀ i, i < 63 → (p i).join (p (i+1))) (init : (p 0).first)
    (endpt : (p 63).last) (mid : halfTest ((p 10).y 0)) : Front := by
  have h : Chain (fun i => (p i).panel) := by
    refine ⟨fun i hi => valid_panel (valid i hi),fun i hi => join_meets (glue i hi),?_,?_,?_,?_⟩
    · funext k
      exact (decode_eval_zero _).trans (init.1 k)
    · intro j
      funext k
      exact (decode_eval_zero _).trans (init.2 j k)
    · funext k
      exact (decode_eval_one _).trans (endpt.1 k)
    · intro j
      funext k
      exact (decode_eval_one _).trans (endpt.2 j k)
  exact h.to_front (half_pass mid)

end Raw

end LengthGrowth.RotatingFront.Short.Packed

#print axioms LengthGrowth.RotatingFront.Short.Packed.Raw.finish
