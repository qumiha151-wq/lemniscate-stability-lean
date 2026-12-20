import SolitonClassification.Reflection.ScaledArcClock

/-! # Identifying the exact elliptic integral in scaled arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Timing
open Axes Oval

def lengthAt (a ξ : ℝ) := cumulative (ovalWeight a) ξ/omega0

theorem length_d (a ξ : ℝ) : HasDerivAt (lengthAt a) (ovalWeight a ξ/omega0) ξ :=
  (cumulative_d (weight_cont a) ξ).div_const _

variable {a : ℝ} (i : a∈Ioo (0:ℝ) 1)
include i

theorem start : angleAt a 0=0 := by
  have k := phase_time i 0
  rw [time_zero] at k
  rw [angleAt,k,mul_zero,anomaly_zero i.1]

theorem angular_d (τ : ℝ) :
    HasDerivAt (angleAt a) (omega0/ovalWeight a (angleAt a τ)) τ := by
  apply ((anomaly_d i.1 _).comp τ ((phase_d i τ).const_mul (quarterMass a))).congr_deriv
  have p := Bearing.weight i.1 (angleAt a τ)
  have k := quarterMass_pos a
  change omega0/(ovalWeight a (angleAt a τ))^2 *
    (quarterMass a*(quarterMass a/√((ovalWeight a (angleAt a τ))^2))⁻¹)=_
  rw [Real.sqrt_sq p.le];field_simp

theorem parameter_integral (τ : ℝ) : lengthAt a (angleAt a τ)=τ := by
  let g (x : ℝ) := lengthAt a (angleAt a x)-x
  have d (x : ℝ) : HasDerivAt g 0 x := by
    apply (((length_d a _).comp x (angular_d i x)).sub (hasDerivAt_id' x)).congr_deriv
    have := Bearing.weight i.1 (angleAt a x)
    have := omega0_pos
    field_simp
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) τ 0
  simpa only [g,start i,show lengthAt a 0=0 by simp [lengthAt,cumulative],sub_zero,sub_eq_zero]
    using h

theorem parameter_unique (τ ξ : ℝ) : lengthAt a ξ=τ ↔ ξ=angleAt a τ := by
  have w : StrictMono (lengthAt a) :=
    strictMono_of_deriv_pos fun x => (length_d _ x).deriv.symm ▸ div_pos (Bearing.weight i.1 _) omega0_pos
  exact ⟨fun h => w.injective (h.trans (parameter_integral i τ).symm),
    fun h => h.symm ▸ parameter_integral i τ⟩

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.angular_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.parameter_integral
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.parameter_unique
