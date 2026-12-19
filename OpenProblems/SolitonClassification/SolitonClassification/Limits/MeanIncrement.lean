import SolitonClassification.Limits.TurnReturn

/-! # Every fixed window realizes the average rotation rate somewhere -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem periodic_increment {f : ℝ → ℝ} {u : ℝ}
    (c : Continuous f) (p : Function.Periodic f u) (l : 0<u) (h : ℝ) :
    ∃ x, f (x+h)=f x := by
  obtain ⟨s,m⟩ := Pitch.peak c p l
  obtain ⟨t,n⟩ := Pitch.peak c.neg (fun x => congrArg Neg.neg (p x)) l
  have a : Continuous (fun x => f (x+h)-f x) := (c.comp (continuous_id'.add continuous_const)).sub c
  obtain ⟨x,e⟩ := intermediate_value_univ s t a (show (0:ℝ)∈Icc _ _ from
    ⟨sub_nonpos.mpr (m _),sub_nonneg.mpr (neg_le_neg_iff.mp (n _))⟩)
  exact ⟨x,sub_eq_zero.mp e⟩

theorem mean_increment {f : ℝ → ℝ} {u α : ℝ}
    (c : Continuous f) (l : 0<u) (j : ∀ x, f (x+u)=f x+α) (h : ℝ) :
    ∃ x, f (x+h)-f x=α/u*h := by
  let g (x : ℝ) := f x-α/u*x
  have a : Continuous g := c.sub (continuous_const.mul continuous_id')
  have b : Function.Periodic g u := by
    intro x
    unfold g
    rw [j,mul_add,div_mul_cancel₀ _ l.ne']
    ring
  obtain ⟨x,e⟩ := periodic_increment a b l h
  exact ⟨x,by unfold g at e;linarith⟩

theorem Profile.mean_direction (p : Profile) {u : ℝ} (k : p.SupportLap u)
    (h : ∀ x, 0<p.slow.w x) (v : ℝ) :
    ∃ x, p.slow.e (x+v)=spin (p.totalTurn u/u*v)*p.slow.e x := by
  obtain ⟨x,j⟩ := mean_increment (p.heading_cont h) k.positive (p.heading_step k) v
  exact ⟨x,by rw [←j,p.direction_sub (h x) (h (x+v))]⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.mean_increment
#print axioms ClosedSimilarity.Limits.Profile.mean_direction
