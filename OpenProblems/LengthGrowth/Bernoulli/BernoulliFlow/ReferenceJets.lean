import BernoulliFlow.NormalizedJets

/-! # The oscillator supplies a smooth bounded comparison at every order -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

theorem oscillator_smooth (n : ℕ) : ContDiff ℝ n K ∧ ContDiff ℝ n D := by
  induction n with
  | zero => exact ⟨contDiff_zero.mpr K_c,contDiff_zero.mpr D_c⟩
  | succ n ih =>
    rw [show ((n+1:ℕ) : ℕ∞ω)=(n : ℕ∞ω)+1 by simp,contDiff_succ_iff_deriv,
      contDiff_succ_iff_deriv]
    refine ⟨⟨fun t => (K_d t).differentiableAt,by simp,?_⟩,
      fun t => (D_d t).differentiableAt,by simp,?_⟩
    · rw [show deriv K=D from funext (fun t => (K_d t).deriv)];exact ih.2
    rw [show deriv D=(fun t => -2/9*K t^3) from funext (fun t => (D_d t).deriv)]
    exact contDiff_const.mul (ih.1.pow 3)

theorem K_s : ContDiff ℝ ∞ K := contDiff_infty.mpr (fun n => (oscillator_smooth n).1)

def refJ (i : ℕ) := iteratedDeriv i K
theorem refJ_d (n : ℕ) (x : ℝ) : HasDerivAt (refJ n) (refJ (n+1) x) x := by
  unfold refJ;rw [iteratedDeriv_succ]
  exact ((oscillator_smooth (n+1)).1.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n) x).hasDerivAt

theorem refJ_p (n : ℕ) : Function.Periodic (refJ n) tau := by
  induction n with
  | zero => simpa only [refJ,iteratedDeriv_zero] using K_p
  | succ n ih => exact period_d ih (refJ_d n)

@[fun_prop] theorem refJ_c (n : ℕ) : Continuous (refJ n) := cont (refJ_d n)

theorem translated_bound {g : ℝ → ℝ} (k : Continuous g) (p : Function.Periodic g tau)
    (a : ℝ → ℝ) : Bounded (fun t x => g (x-a t)) := by
  obtain ⟨s,m⟩ := periodic_max p k
  exact ⟨|g s|+1,by positivity,Eventually.of_forall (fun t x =>
    (m _).trans (le_add_of_nonneg_right zero_le_one))⟩

def phase (c : ForwardImmersion) (t : ℝ) := Classical.choose (dist_best c t)
theorem phase_best (c : ForwardImmersion) (t : ℝ) :
    test c (phase c t) t=distance c t := Classical.choose_spec (dist_best c t)
def modelJ (c : ForwardImmersion) (n : ℕ) (t x : ℝ) := refJ n (x-phase c t)
theorem modelJ_d (c : ForwardImmersion) (n : ℕ) (t x : ℝ) :
    HasDerivAt (modelJ c n t) (modelJ c (n+1) t x) x :=
  translate_deriv (refJ_d n) (-phase c t) x
theorem modelJ_bound (c : ForwardImmersion) (n : ℕ) : Bounded (modelJ c n) :=
  translated_bound (refJ_c n) (refJ_p n) _
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.K_s
#print axioms BernoulliFlow.Evolution.refJ_d
#print axioms BernoulliFlow.Evolution.modelJ_bound
