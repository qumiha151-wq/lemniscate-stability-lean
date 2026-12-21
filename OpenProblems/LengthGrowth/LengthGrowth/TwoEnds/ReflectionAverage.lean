import LengthGrowth.TwoEnds.TransportAverage

/-! # The normalized test mean is the average of the direct and reflected means -/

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

open LengthGrowth.TwoEnds.Motion.System

theorem Transported.reflect_mean (h : M.Transported j Z) (ht : 0 ≤ t) (c : Continuous f) :
    Winding.mean (loopScale t) (Winding.position (M.mx Z) (M.my Z) t) (M.mv Z t) f =
      (arcMean M (loopClock t) f +
        arcMean M (loopClock t) (fun z => f (-conj z)))/2 := by
  have p := loopClock_pos ht
  have i := twin_integral (f := fun z => f (M.fullPlace (loopClock t) z))
    (g := fun z => f (M.locus (loopClock t) z))
    (h := fun z => f (-conj (M.locus (loopClock t) z)))
    (c.comp (h.toAligned.full_cont M p)) (fun _ k => congrArg f (M.full_lower _ k))
    (fun _ k => congrArg f (h.toAligned.full_upper M p.le k))
  rw [h.probability M ht c,i,arcMean,arcMean]
  ring

end Data
end Neumann

open Gauge LengthGrowth.Winding
namespace System
variable (D : System a n R l m η C B)
variable {Z : ℝ → ℝ → ℝ} {f : ℂ → ℝ}

theorem Trajectory.probability (h : D.Trajectory x Z) (k : Winding.Test f) :
    Tendsto (fun t => Winding.mean (loopScale (t+1))
      (Winding.position (afterOne ((D.data x).mx Z)) (afterOne ((D.data x).my Z)) t)
      (afterOne ((D.data x).mv Z) t) f) atTop (𝓝 (uniform f)) := by
  have r : Tendsto (fun t : ℝ => loopClock (t+1)) atTop atTop :=
    loopClock_top.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)
  have a := h.toEvolution.arc_limit D h.accurate k
  have b := h.toEvolution.arc_limit D h.accurate k.negative.conjugate
  have w := (((a.add b).div_const 2).comp r)
  rw [uniform_x,← two_mul,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at w
  apply w.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (h.material.reflect_mean _ (add_nonneg ht zero_le_one) k.cont).symm

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.reflect_mean
#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.probability
