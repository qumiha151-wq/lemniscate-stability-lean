import BernoulliFlow.JetDecay

/-! # Force and dilation along an arbitrary optimal phase -/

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

def ref (c : ForwardImmersion) (g : ℝ → ℝ) (t x : ℝ) := g (x-phase c t)

theorem ref_d (c : ForwardImmersion) {g v : ℝ → ℝ}
    (d : ∀ x,HasDerivAt g (v x) x) (t x : ℝ) :
    HasDerivAt (ref c g t) (ref c v t x) x :=
  translate_deriv d (-phase c t) x

theorem ref_c (c : ForwardImmersion) {g : ℝ → ℝ} (p : Continuous g) (t : ℝ) :
    Continuous (ref c g t) := by unfold ref;fun_prop

theorem ref_avg (c : ForwardImmersion) {g : ℝ → ℝ} (p : Function.Periodic g tau) (t : ℝ) :
    av (ref c g t)=av g := av_shift p (-phase c t)

theorem ref_zero : refJ 0=K := iteratedDeriv_zero
theorem ref_one : refJ 1=D := by
  unfold refJ;rw [iteratedDeriv_one];exact funext fun x => (K_d x).deriv
theorem ref_two (x : ℝ) : refJ 2 x= -2/9*K x^3 := by
  have i := refJ_d 1 x
  rw [ref_one] at i
  exact i.unique (D_d x)

namespace Inside
variable (a : Inside c s)
include a

theorem compare_κ : Compare c (κ c) (ref c K) := by
  apply (a.compare_all 0).change
  · intro t x;rw [zeroJ]
  · intro t x;rw [modelJ,ref_zero,ref]

theorem compare_κ₁ : Compare c (κ₁ c) (ref c D) := by
  apply (a.compare_all 1).change (fun _ _ => rfl)
  intro t x;rw [modelJ,ref_one,ref]

theorem compare_force : Compare c (forceN c) (ref c baseF) := by
  apply ((a.compare_all 2).add ((a.compare_κ.pow 3).div_const 2)).change
  · intro t x;rw [twoJ,force_id]
  intro t x;rw [modelJ,ref_two];unfold ref baseF;ring

theorem compare_dilation :
    Compare c (fun t _ => dilation c t) (fun _ _ => baseRate) := by
  have i := (a.compare_κ.mul a.compare_force).avg (fun t => by fun_prop)
    (fun t => (ref_c c K_c t).fun_mul (ref_c c baseFc t))
  apply i.change
  · intro t x;exact mean_work c t
  intro t x
  exact (ref_avg c (g:=fun y => K y*baseF y) (K_p.mul baseFp) t).trans base_avg

theorem dilation_limit : Tendsto (dilation c) atTop (𝓝 baseRate) := by
  have h : Tendsto (fun t => dilation c t-baseRate) atTop (𝓝 0) :=
    a.compare_dilation.err.at_label a (fun _ => 0)
  simpa only [sub_add_cancel,zero_add] using h.add_const baseRate
end Inside
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.compare_force
#print axioms BernoulliFlow.Evolution.Inside.dilation_limit
