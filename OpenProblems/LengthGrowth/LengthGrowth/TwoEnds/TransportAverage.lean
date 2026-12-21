import LengthGrowth.TwoEnds.MirroredPosition

/-! # Cancellation of the speed and the label Jacobian in the physical probability measure -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

variable {j : ℤ} {u σ : ℝ}

variable {Z : ℝ → ℝ → ℝ}

open LengthGrowth.Winding
variable {f : ℂ → ℝ}

theorem physical_locus (Z : ℝ → ℝ → ℝ) (t z : ℝ) :
    Winding.position (M.mx Z) (M.my Z) t z / (loopScale t:ℂ) =
      M.fullPlace (loopClock t) (pureZ Z t z) := by
  have k : (loopScale t:ℂ) ≠ 0 := by exact_mod_cast (loopScale_pos t).ne'
  simp only [fullPlace,Winding.position,mx,my,relabel,pathX,pathY]
  push_cast
  field_simp

theorem Transported.probability (h : M.Transported j Z) (ht : 0 ≤ t) (c : Continuous f) :
    Winding.mean (loopScale t) (Winding.position (M.mx Z) (M.my Z) t) (M.mv Z t) f =
      (∫ z in (0:ℝ)..4, f (M.fullPlace (loopClock t) z))/4 := by
  let g := fun z => f (M.fullPlace (loopClock t) z)
  have q := labels_change h.labels ht
  have v := substitute ((M.full_periodic (loopClock t)).comp f)
    (c.comp (h.toAligned.full_cont M (loopClock_pos ht))) q
  have p : (∫ z in (0:ℝ)..4, deriv (pureZ Z t) z) = 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => q.smooth z)
      (q.continuous.intervalIntegrable _ _),q.endpoints,add_sub_cancel_left]
  have w : 0 < M.pace t :=
    mul_pos (loopScale_pos _) (div_pos (h.positive _) two_pos)
  have a (z : ℝ) : M.mv Z t z * f (Winding.position (M.mx Z) (M.my Z) t z / (loopScale t:ℂ)) =
      M.pace t * (g (pureZ Z t z) * deriv (pureZ Z t) z) := by
    rw [physical_locus,mv,relSpeed,mul_assoc,mul_comm (deriv _ _)]
  change (∫ z in (0:ℝ)..4, g (pureZ Z t z) * deriv (pureZ Z t) z) = ∫ z in (0:ℝ)..4, g z at v
  unfold Winding.mean
  simp_rw [a]
  rw [intervalIntegral.integral_const_mul,v]
  unfold mv relSpeed
  rw [intervalIntegral.integral_const_mul,p]
  exact mul_div_mul_left _ _ w.ne'

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.probability
