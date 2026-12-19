import BernoulliFlow.ForceJets

/-! # Cancellation of the reference angular velocity and its derivative -/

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

def spin (c : ForwardImmersion) (t x : ℝ) := V c t x*κ c t x-forceN₁ c t x

def spinD (c : ForwardImmersion) (t x : ℝ) :=
  (dilation c t-κ c t x*forceN c t x)*κ c t x+V c t x*κ₁ c t x-forceN₂ c t x

theorem spin_d (c : ForwardImmersion) (t x : ℝ) :
    HasDerivAt (spin c t) (spinD c t x) x :=
  ((V_d c t x).mul (κ_d c t x)).sub (forceN₁_d c t x)

theorem Compare.to_zero {f : Field} (p : Compare c f (fun _ _ => 0)) : Rapid c f := by
  simpa only [sub_zero] using p.err

namespace Inside
variable (a : Inside c s)
include a

theorem compare_first : Compare c (forceN₁ c) (ref c (fun x => K x*baseV x)) := by
  have i := (a.compare_all 3).add (((Compare.fixed c (3/2)).mul (a.compare_κ.pow 2)).mul
    a.compare_κ₁)
  exact i.change (actual1 c) (fun _ _ => target1 _)

theorem compare_second :
    Compare c (forceN₂ c) (ref c (fun x => D x*baseV x+K x*(baseRate-K x*baseF x))) := by
  have i := ((a.compare_all 4).add (((Compare.fixed c 3).mul a.compare_κ).mul
    (a.compare_κ₁.pow 2))).add (((Compare.fixed c (3/2)).mul (a.compare_κ.pow 2)).mul
    (a.compare_all 2))
  exact i.change (actual2 c) (fun _ _ => target2 _)

theorem spin_small : Rapid c (spin c) := by
  apply Compare.to_zero
  apply ((a.compare_V.mul a.compare_κ).sub a.compare_first).change (fun _ _ => rfl)
  intro t x;unfold ref;ring

theorem spinD_small : Rapid c (spinD c) := by
  apply Compare.to_zero
  have i := ((a.compare_dilation.sub (a.compare_κ.mul a.compare_force)).mul a.compare_κ).add
    (a.compare_V.mul a.compare_κ₁)
  apply (i.sub a.compare_second).change (fun _ _ => rfl)
  intro t x;unfold ref;ring
end Inside
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.spin_small
#print axioms BernoulliFlow.Evolution.Inside.spinD_small
