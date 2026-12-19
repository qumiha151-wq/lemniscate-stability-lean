import BernoulliFlow.ReferenceJets

/-! # Periodic error jets and their global bounds -/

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

def errorJ (c : ForwardImmersion) (n : ℕ) (t x : ℝ) := curveJ c n t x-modelJ c n t x
variable (c) (n : ℕ)
theorem modelJ_p (t : ℝ) : Function.Periodic (modelJ c n t) tau := by
  intro x;unfold modelJ;rw [add_sub_right_comm,refJ_p n]
@[fun_prop] theorem modelJ_c (t : ℝ) : Continuous (modelJ c n t) := cont (modelJ_d c n t)

theorem errorJ_d (t x : ℝ) : HasDerivAt (errorJ c n t) (errorJ c (n+1) t x) x :=
  (curveJ_d c n t x).sub (modelJ_d c n t x)
theorem errorJ_p (t : ℝ) : Function.Periodic (errorJ c n t) tau :=
  (curveJ_p c n t).sub (modelJ_p c n t)
@[fun_prop] theorem errorJ_c (t : ℝ) : Continuous (errorJ c n t) := cont (errorJ_d c n t)

theorem errorJ_jet (t : ℝ) :
    Jet (errorJ c n t) (errorJ c (n+1) t) (errorJ c (n+2) t) :=
  ⟨errorJ_p c n t,errorJ_d c n t,errorJ_d c (n+1) t,errorJ_c c (n+2) t⟩

theorem error_sq (t : ℝ) : rms (errorJ c 0 t)^2=distance c t := by
  rw [←phase_best c t,test,loss_fixed (κ_p c t),rsq]
  unfold errorJ modelJ refJ;rw [zeroJ,iteratedDeriv_zero]

theorem error_raw (t : ℝ) : raw (errorJ c 0 t)^2=tau*distance c t := by
  rw [rscale,error_sq]

namespace Inside
variable {c} (a : Inside c s)
include a

theorem error_bound : Bounded (errorJ c n) := by
  have u : Bounded (fun t x => -modelJ c n t x) := by
    simpa only [Bounded,abs_neg] using modelJ_bound c n
  unfold errorJ
  simpa only [sub_eq_add_neg] using (a.jetBound n).add u

theorem raw_bound :
    ∃ M : ℝ,0<M ∧ ∀ᶠ t in atTop, raw (errorJ c n t) ≤ M := by
  obtain ⟨M,p,h⟩ := a.error_bound n
  refine ⟨3*M,by positivity,?_⟩
  filter_upwards [h] with t u
  have b := r_abs (errorJ_c c n t) p.le u
  have q : tau≤9 := by unfold tau;linarith only [pi_lt_d20]
  apply (sq_le_sq₀ (un _) (by positivity)).mp
  rw [rscale]
  linarith only [mul_le_mul q (pow_le_pow_left₀ (rn _) b 2) (sq_nonneg _) (by norm_num)]
end Inside
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.error_sq
#print axioms BernoulliFlow.Evolution.Inside.raw_bound
