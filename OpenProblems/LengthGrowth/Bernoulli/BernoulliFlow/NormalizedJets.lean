import BernoulliFlow.ComparisonAlgebra

/-! # Normalized arclength derivatives on the full real line -/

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

def curveJ (c : ForwardImmersion) (i : ℕ) (t x : ℝ) :=
  rad c t^(i+1)*Smoothing.jet (X c t) i (point c t x)

variable (c) (i : ℕ)

theorem curveJ_d (t x : ℝ) :
    HasDerivAt (curveJ c i t) (curveJ c (i+1) t x) x :=
  unit_d c t x (i+1) (Smoothing.jet_s (slice c t) i)

theorem curveJ_p (t : ℝ) : Function.Periodic (curveJ c i t) tau := by
  have p : Function.Periodic (Smoothing.jet (X c t) i) c.period :=
    Smoothing.jet_p (slice c t) i
  intro x;unfold curveJ;rw [point_period,p]

@[fun_prop] theorem curveJ_c (t : ℝ) : Continuous (curveJ c i t) := cont (curveJ_d c i t)

theorem zeroJ : curveJ c 0=κ c := by funext t x;unfold curveJ κ;rw [Nat.zero_add,pow_one];rfl
theorem oneJ : curveJ c 1=κ₁ c := rfl
theorem twoJ : curveJ c 2=κ₂ c := rfl

theorem curveJ_eq (t x : ℝ) :
    (Family.ofCurve c).f t i (x/tau)=tau^(i+1)*curveJ c i t x := by
  change Smoothing.K (slice c t) i (x/tau)=_
  unfold Smoothing.K Smoothing.pull curveJ point X rad
  rw [←mul_assoc,←mul_pow,mul_div_cancel₀ _ tp.ne',
    show (slice c t).length*(x/tau)=(slice c t).length/tau*x by ring]

theorem Inside.jetBound {c : ForwardImmersion} (a : Inside c s) (n : ℕ) :
    Bounded (curveJ c n) := by
  obtain ⟨M,p,h⟩ := (Family.ofCurve c).sup_bounds a.regularity n
  have j := pow_pos tp (n+1)
  refine ⟨M/tau^(n+1),div_pos p j,?_⟩
  filter_upwards [h] with t b
  intro x
  obtain ⟨y,r,e⟩ := (curveJ_p c n t).exists_mem_Ico tp x 0
  rw [zero_add] at r
  have k := b (y/tau) ⟨div_nonneg r.1 tp.le,(div_le_one tp).mpr r.2.le⟩
  rw [curveJ_eq,abs_mul,abs_of_pos j] at k
  rw [e,le_div_iff₀ j,mul_comm]
  exact k
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.curveJ_eq
#print axioms BernoulliFlow.Evolution.Inside.jetBound
