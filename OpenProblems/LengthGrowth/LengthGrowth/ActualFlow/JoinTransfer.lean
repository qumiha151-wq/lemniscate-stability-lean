import LengthGrowth.ActualFlow.JoinSpace
import LengthGrowth.ActualFlow.JoinTest
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Move the first localized spatial derivative to the right test function.
Reflection cancels the sign from integration by parts. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 800000

private theorem transfer_segment {L : ℝ} (hL : 0 ≤ L) {f g A B : ℝ → ℂ}
    (hf : Segment L f (fun y => -g y)) (ha : Segment L A B) (hz : f 0 = 0) (he : f L = 0) :
    IntegrableOn (fun y => f y * B y) (Ioc 0 L) ∧
    IntegrableOn (fun y => g y * A y) (Ioc 0 L) ∧
    (∫ y in Ioc 0 L, f y * B y) = ∫ y in Ioc 0 L, g y * A y := by
  have i := (ha 0 L le_rfl hL le_rfl).1.continuousOn_mul (hf.cont le_rfl hL le_rfl)
  have j : IntervalIntegrable g volume 0 L := by
    have n : IntervalIntegrable (-g) volume 0 L := (hf 0 L le_rfl hL le_rfl).1
    simpa only [neg_neg] using n.neg
  have k := j.mul_continuousOn (ha.cont le_rfl hL le_rfl)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp i,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp k, ?_⟩
  have s := (hf.mul ha 0 L le_rfl hL le_rfl).2
  simp only [hz, he, zero_mul, sub_self, neg_mul, ← sub_eq_add_neg] at s
  rw [intervalIntegral.integral_sub i k, intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_of_le hL] at s
  exact sub_eq_zero.mp s.symm

private theorem reflected_test {a w : ℝ} (z : Test a w) (t L : ℝ) :
    Segment L (fun y => conj (z.f (t,L-y))) (fun y => -conj (z.dx t (L-y))) := by
  have h : Segment L (fun y => conj (z.f (t,y))) (fun y => conj (z.dx t y)) := by
    have c : Continuous (fun y => conj (z.dx t y)) :=
      Complex.continuous_conj.comp (z.dx_cont.comp (continuous_const.prodMk continuous_id))
    have d (y : ℝ) : HasDerivAt (fun r => conj (z.f (t,r))) (conj (z.dx t y)) y :=
      (z.dx_deriv t y).star
    intro x y _ _ _
    exact ⟨c.intervalIntegrable x y,
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
        (c.intervalIntegrable x y)).symm⟩
  simpa only [pow_zero, one_mul, Nat.zero_add, pow_one, neg_one_mul] using h.reflected 0

theorem transfer {a w : ℝ} (z : Test a w) {t : ℝ} (hL : 1 ≤ lengthAt a w t) (u : Edge.E) :
    IntegrableOn (fun y => conj (z.f (t,lengthAt a w t-y)) *
      cutJet (lengthAt a w t) y (fun i => u.val i y) 1) (Ioc 0 (lengthAt a w t)) ∧
    IntegrableOn (fun y => conj (z.dx t (lengthAt a w t-y)) *
      cutJet (lengthAt a w t) y (fun i => u.val i y) 0) (Ioc 0 (lengthAt a w t)) ∧
    (∫ y in Ioc 0 (lengthAt a w t), conj (z.f (t,lengthAt a w t-y)) *
      cutJet (lengthAt a w t) y (fun i => u.val i y) 1) =
    ∫ y in Ioc 0 (lengthAt a w t), conj (z.dx t (lengthAt a w t-y)) *
      cutJet (lengthAt a w t) y (fun i => u.val i y) 0 := by
  let L := lengthAt a w t
  let f (y : ℝ) := conj (z.f (t,L-y))
  let g (y : ℝ) := conj (z.dx t (L-y))
  let r (j : Fin 5) (y : ℝ) := cutJet L y (fun i => spatialRep u.val i y) j
  let b (j : Fin 5) (y : ℝ) := cutJet L y (fun i => u.val i y) j
  have ha : Segment L (r 0) (r 1) :=
    (cjet_segment L 0).mul (spatialRep_segment L u.property.1 0)
  have hf : Segment L f (fun y => -g y) := reflected_test z t L
  have hz : f 0 = 0 := by
    unfold f
    rw [sub_zero, (z.off t L (Or.inr (Or.inr (Or.inr le_rfl)))).1, map_zero]
  have he : f L = 0 := by
    unfold f
    rw [sub_self, (z.off t 0 (Or.inr (Or.inr (Or.inl le_rfl)))).1, map_zero]
  obtain ⟨hi,hj,hk⟩ := transfer_segment (zero_le_one.trans hL) hf ha hz he
  have eq (d : ℝ → ℂ) (j : Fin 5) :
      (fun y => d y * r j y) =ᵐ[volume.restrict (Ioc 0 L)] fun y => d y * b j y := by
    have e : ∀ᵐ y ∂half, ∀ i, spatialRep u.val i y = u.val i y :=
      ae_all_iff.mpr (spatialRep_ae u.property.1)
    have sub : volume.restrict (Ioc 0 L) ≤ half :=
      Measure.restrict_mono (fun _ hx => hx.1) le_rfl
    filter_upwards [ae_mono sub e] with y hy
    simp only [r, b, funext hy]
  exact ⟨hi.congr (eq f 1), hj.congr (eq g 0),
    (integral_congr_ae (eq f 1)).symm.trans (hk.trans (integral_congr_ae (eq g 0)))⟩

#print axioms transfer

end LengthGrowth.RotatingFront.Rows.Join
