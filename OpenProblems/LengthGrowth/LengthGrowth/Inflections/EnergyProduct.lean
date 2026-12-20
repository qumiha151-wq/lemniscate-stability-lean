import LengthGrowth.Inflections.BendingAsymptotic

/-! # The normalized product of length and bending energy on the actual immersion -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ}
variable {W : LoopData} {Q : ℝ → ℝ → ℝ}

variable {Z : ℝ → ℝ → ℝ}
variable (e : Evolution a C R B η l W Q) (h : Labels Z)
variable {b : ℝ}

include e h

theorem product_limit {X Y θ K P S : ℝ → ℝ → ℝ} (hb : 0 ≤ b)
    (hf : FreeLoop X Y θ K P S (relSpeed (physSpeed l) Z)) :
    Tendsto (fun t => 2 * planeLength (restart b X t) (restart b Y t) *
      bending (restart b (relabel (physK W) Z) t)
        (restart b (relSpeed (physSpeed l) Z) t) / (Real.log t)^2)
        atTop (𝓝 (4*a.w^2)) := by
  obtain ⟨d,g,v⟩ := energy_expansion e h hb
  have u := log_normalize (f:=fun t => loopScale (t+b) * bending
    (restart b (relabel (physK W) Z) t) (restart b (relSpeed (physSpeed l) Z) t)) v
  have w := log_normalize (f:=fun t => 2*l (loopClock (t+b))) g
  rw [sq]
  apply ((w.mul u).const_mul 4).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have i : planeLength (restart b X t) (restart b Y t) =
      4 * (loopScale (t+b)*l (loopClock (t+b))) := h.length hf (add_nonneg ht hb)
  rw [i]
  ring

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.product_limit
