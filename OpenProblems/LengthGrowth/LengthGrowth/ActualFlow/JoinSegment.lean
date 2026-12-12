import LengthGrowth.ActualFlow.JoinSymbol
import Mathlib.MeasureTheory.Integral.Prod

/-! Calculus of continuous representatives with integrable weak derivatives on a segment.
The product rule uses Fubini and requires no pointwise differentiability. -/

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 700000

def Segment (L : ℝ) (f g : ℝ → ℂ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ L →
    IntervalIntegrable g volume x y ∧ f y - f x = ∫ r in x..y, g r

namespace Segment

variable {L : ℝ} {f g a b : ℝ → ℂ}

theorem congr (h : Segment L f g) {F G : ℝ → ℂ}
    (hf : ∀ x, f x = F x) (hg : ∀ x, g x = G x) : Segment L F G := by
  rw [← funext hf, ← funext hg]
  exact h

theorem cont (h : Segment L f g) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) :
    ContinuousOn f (uIcc x y) := by
  have c := intervalIntegral.continuousOn_primitive_interval' (h x y hx hxy hy).1 left_mem_uIcc
  refine (continuousOn_const (c := f x) |>.add c).congr ?_
  intro t ht
  rw [uIcc_of_le hxy] at ht
  exact (sub_eq_iff_eq_add'.mp (h x t hx ht.1 (ht.2.trans hy)).2)

theorem add (h : Segment L f g) (k : Segment L a b) :
    Segment L (fun x => f x + a x) (fun x => g x + b x) := by
  intro x y hx hxy hy
  obtain ⟨hi, he⟩ := h x y hx hxy hy
  obtain ⟨ki, ke⟩ := k x y hx hxy hy
  refine ⟨hi.add ki, ?_⟩
  rw [intervalIntegral.integral_add hi ki, ← he, ← ke]
  ring

theorem scale (h : Segment L f g) (c : ℂ) :
    Segment L (fun x => c * f x) (fun x => c * g x) := by
  intro x y hx hxy hy
  obtain ⟨hi, he⟩ := h x y hx hxy hy
  refine ⟨hi.const_mul c, ?_⟩
  rw [intervalIntegral.integral_const_mul, ← he, mul_sub]

theorem reflected (h : Segment L f g) (n : ℕ) :
    Segment L (fun x => (-1 : ℂ)^n * f (L-x)) (fun x => (-1 : ℂ)^(n+1) * g (L-x)) := by
  intro x y hx hxy hy
  obtain ⟨hi, he⟩ := h (L-y) (L-x) (by linarith) (by linarith) (by linarith)
  have hr : IntervalIntegrable (fun r => g (L-r)) volume x y := by
    simpa only [sub_sub_cancel] using (hi.comp_sub_left L).symm
  refine ⟨hr.const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left, ← he, pow_succ]
  ring

private theorem triangle {s t : ℝ} (ha : Integrable a (volume.restrict (Ioc s t)))
    (hb : Integrable b (volume.restrict (Ioc s t))) :
    (∫ x in Ioc s t, a x * (∫ y in Ioc s x, b y)) =
      ∫ y in Ioc s t, (∫ x in Ioc y t, a x) * b y := by
  let μ : Measure ℝ := volume.restrict (Ioc s t)
  let F (x y : ℝ) := if y < x then a x * b y else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    exact (ha.mul_prod hb).indicator
      (show MeasurableSet {z : ℝ × ℝ | z.2 < z.1} from
        measurableSet_lt measurable_snd measurable_fst)
  calc
    _ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have eq : Iio x ∩ Ioc s t = Ioo s x := by
        ext y
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hx.2⟩⟩
      have fd : F x = (Iio x).indicator (fun y => a x * b y) := by
        funext y
        simp only [F, indicator, mem_Iio]
      rw [fd, integral_indicator measurableSet_Iio, show μ = volume.restrict (Ioc s t) from rfl,
        Measure.restrict_restrict measurableSet_Iio, eq, integral_const_mul,
        integral_Ioc_eq_integral_Ioo]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have eq : Ioi y ∩ Ioc s t = Ioc y t := by
        ext x
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans h.1, h.2⟩⟩
      have fd : (fun x => F x y) = (Ioi y).indicator (fun x => a x * b y) := by
        funext x
        simp only [F, indicator, mem_Ioi]
      rw [fd, integral_indicator measurableSet_Ioi, show μ = volume.restrict (Ioc s t) from rfl,
        Measure.restrict_restrict measurableSet_Ioi, eq, integral_mul_const]

theorem mul (h : Segment L f g) (k : Segment L a b) :
    Segment L (fun x => f x * a x) (fun x => f x * b x + g x * a x) := by
  intro x y hx hxy hy
  obtain ⟨hi, he⟩ := h x y hx hxy hy
  obtain ⟨ki, ke⟩ := k x y hx hxy hy
  have u := ki.continuousOn_mul (h.cont hx hxy hy)
  have v := hi.mul_continuousOn (k.cont hx hxy hy)
  refine ⟨u.add v, ?_⟩
  rw [intervalIntegral.integral_add u v]
  rw [intervalIntegral.integral_of_le hxy] at he ke
  rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
  have ih := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp hi
  have ik := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp ki
  have iu := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp u
  have iv := (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp v
  have h₁ : (∫ r in Ioc x y, g r * a r) - (f y - f x) * a x =
      ∫ r in Ioc x y, g r * (∫ s in Ioc x r, b s) := by
    rw [he, ← integral_mul_const, ← integral_sub iv (ih.mul_const _)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have e := (k x r hx hr.1.le (hr.2.trans hy)).2
    rw [intervalIntegral.integral_of_le hr.1.le] at e
    rw [← e, mul_sub]
  have h₂ : (∫ r in Ioc x y, (∫ s in Ioc r y, g s) * b r) =
      f y * (a y - a x) - ∫ r in Ioc x y, f r * b r := by
    rw [ke, ← integral_const_mul, ← integral_sub (ik.const_mul _) iu]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have e := (h r y (hx.trans hr.1.le) hr.2 hy).2
    rw [intervalIntegral.integral_of_le hr.2] at e
    rw [← e, sub_mul]
  have e := h₁.trans ((triangle ih ik).trans h₂)
  linear_combination -e

end Segment

#print axioms Segment.mul
#print axioms Segment.reflected
#print axioms Segment.cont

end LengthGrowth.RotatingFront.Rows.Join
