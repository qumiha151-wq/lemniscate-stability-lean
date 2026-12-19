import BernoulliFlow.Sublevel

/-! # The scale-invariant time and a weighted distance -/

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

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

def time (t : ℝ) := ∫ x in (0:ℝ)..t,clockRate c x

theorem time_d (t : ℝ) : HasDerivAt (time c) (clockRate c t) t :=
  intervalIntegral.integral_hasDerivAt_right ((clock_c c).intervalIntegrable 0 t)
    ((clock_c c).stronglyMeasurableAtFilter _ _) (clock_c c).continuousAt

@[fun_prop] theorem time_c : Continuous (time c) := cont (time_d c)

theorem time_zero : time c 0=0 := by simp [time]

theorem time_mono : StrictMono (time c) := strictMono_of_deriv_pos (fun x => by
  rw [(time_d c x).deriv];exact clock_pos c x)

theorem time_nn (ht : 0≤t) : 0≤time c t := by
  rw [←time_zero c];exact (time_mono c).monotone ht

theorem contact_rate (hf : c.IsNormalFEF) (z : turn c=0) (ht : 0<t)
    (b : distance c t ≤ 0.32504^2) :
    ∃ d ≤ -0.058*clockRate c t*distance c t, Touch (distance c) t d := by
  obtain ⟨s,d,e,g,l⟩ := contact c hf z ht b
  exact ⟨d,l,test c s,dist_le c s,e,g⟩

def weight (t : ℝ) := exp (0.058*time c t)
theorem weight_d (t : ℝ) :
    HasDerivAt (weight c) (weight c t*(0.058*clockRate c t)) t :=
  ((time_d c t).const_mul 0.058).exp

theorem wp (t : ℝ) : 0 < weight c t := exp_pos _
@[fun_prop] theorem weight_c : Continuous (weight c) := cont (weight_d c)

end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.contact_rate
#print axioms BernoulliFlow.Evolution.time_mono
#print axioms BernoulliFlow.Evolution.weight_d
