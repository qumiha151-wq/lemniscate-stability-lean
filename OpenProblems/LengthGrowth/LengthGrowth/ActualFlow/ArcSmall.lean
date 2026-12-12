import LengthGrowth.ActualFlow.ArcSelect
import LengthGrowth.ActualFlow.ArcRemainder
import LengthGrowth.ActualFlow.ArcMass

/-! A uniform Lipschitz bound in the initial L¹ norm controls the
nonlinear position remainder. No spatial derivative of the perturbation
is required in this step. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Corrector
variable {R A : ℝ} {k : ℝ → ℝ}

theorem mass_nonneg (hR : 1 ≤ R) (f : ℝ → ℝ) : 0 ≤ massNorm R f := by
  rw [massNorm,intervalIntegral.integral_of_le (zero_le_one.trans hR)]
  exact integral_nonneg fun _ => abs_nonneg _

theorem small_position (hR : 1 ≤ R) (hk : Continuous k) (hA : 0 < A)
    (f : Input → ℝ → ℝ) (hf : ∀ I, IntervalIntegrable (f I) volume 0 R)
    (hb : ∀ I, massNorm R (f I) ≤ A * magnitude R I)
    (hd : ∀ I J, massNorm R (f I - f J) ≤ A * magnitude R (I-J)) :
    SmallError R (radius A / R) (fun I => remainder R k (f I)) := by
  apply scalar_error hR hA
  · have h₀ : massNorm R (f 0) = 0 :=
      le_antisymm (by simpa [magnitude] using hb 0) (mass_nonneg hR _)
    have e := remainder_sq hR hk (hf 0)
    rw [h₀,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at e
    exact abs_nonpos_iff.mp e
  · intro I J
    have hn := (zero_le_one.trans hR)
    have hz := mul_nonneg hn (add_nonneg (mass_nonneg hR (f I)) (mass_nonneg hR (f J)))
    exact (remainder_diff hR hk (hf I) (hf J)).trans
      ((mul_le_mul_of_nonneg_left (hd I J) hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hb I) (hb J)) hn)
          (mul_nonneg hA.le (magnitude_nonneg _ _))))

theorem exact_position (hR : 1 ≤ R) (hk : Continuous k) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R) {h : Targets} {s : ℝ}
    (he : observables R (weight R k) f = h + ((0:ℝ),s))
    (hs : s + remainder R k f = 0) :
    (∫ x in (0:ℝ)..R, (k+f) x) = (∫ x in (0:ℝ)..R, k x) + h.1 ∧
    position R (k+f) = position R k + h.2 := by
  have h₀ : (∫ x in (0:ℝ)..R, f x) = h.1 + 0 := congrArg Prod.fst he
  have h₁ : (∫ x in (0:ℝ)..R, weight R k x * f x) = h.2 + s := congrArg Prod.snd he
  constructor
  · simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (hk.intervalIntegrable 0 R) hf,h₀,add_zero]
  · rw [expand_position hR hk hf,h₁]
    linarith

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.small_position
#print axioms LengthGrowth.RotatingFront.Rows.Join.exact_position
