import SolitonClassification.Gap.SupportScale

/-! # The zero-turn bound is invariant under arbitrary rescaling of the support. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Radius

theorem rescale_zero {C a b L : ℝ}
    (h : ∀ p : Exponential.Circuit, ∀ l, p.SupportLap l →
      Physical.turn p l=0 → p.H^2*p.minimumStress^3≤C)
    (y : PeriodicSupportProfile a b L) (l : 0<L) (v : ¬∃ k, ∀ t, y.k t=k)
    (o : ℝ) (m : ∀ t, magnitude y t≤magnitude y o) (zero : (∫ x in (0:ℝ)..L, y.k x)=0) :
    (sInf (range (magnitude y)))^3≤C*a*magnitude y o := by
  have r := y.dilation_pos l
  let z := Pitch.ofSupport y l v
  let t := (√(√a))⁻¹
  have w : 0<t := by unfold t;positivity
  have sq : t^2=(√a)⁻¹ := by
    unfold t;rw [inv_pow,Real.sq_sqrt (by positivity)]
  have e : t^4*a=1 := by
    rw [show t^4=(t^2)^2 by ring,sq,inv_pow,Real.sq_sqrt r.le,inv_mul_cancel₀ r.ne']
  have peak (x : ℝ) : size (z.rescale t w) x≤size (z.rescale t w) (o/t) := by
    rw [rescaled_size,rescaled_size,mul_div_cancel₀ _ w.ne']
    exact mul_le_mul_of_nonneg_left (m _) (sq_nonneg _)
  let p : Exponential.Circuit := ⟨t^4*a,t^4*b,z.rescale t w,mul_pos (by positivity) r,
    Or.inr e,o/t,peak⟩
  have q : Physical.turn p p.length=0 := (support_turn p).trans ((scale_turn z w).trans zero)
  have k := h p _ p.lap q
  have f : p.H=t^2*magnitude y o := by
    change size (z.rescale t w) (o/t)=_
    rw [rescaled_size,mul_div_cancel₀ _ w.ne']
    rfl
  have d : t^2*sInf (range (magnitude y))=p.H*p.minimumStress :=
    scale_minimum z w (least_value p)
  apply le_of_mul_le_mul_left _ (pow_pos w 6)
  calc
    _ = (p.H*p.minimumStress)^3 := by rw [←d];ring
    _ ≤ C*p.H := by rw [mul_pow];linarith only [mul_le_mul_of_nonneg_right k p.Hp.le]
    _ = _ := by rw [f];linear_combination -C*t^2*magnitude y o*e

theorem invariant_zero :
    ∃ C : ℝ, 0<C ∧ ∀ {a b L : ℝ} (y : PeriodicSupportProfile a b L), 0<L →
      (¬∃ k, ∀ t, y.k t=k) → ∀ o : ℝ, (∀ t, magnitude y t≤magnitude y o) →
      (∫ x in (0:ℝ)..L, y.k x)=0 → (sInf (range (magnitude y)))^3≤C*a*magnitude y o := by
  obtain ⟨C,i,h⟩ := zero_turn_bound
  exact ⟨C,i,fun _ => rescale_zero h _⟩

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.invariant_zero
