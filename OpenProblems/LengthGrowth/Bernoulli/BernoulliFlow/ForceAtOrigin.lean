import BernoulliFlow.PhaseEnergy
import BernoulliFlow.PositionMotion

/-! # The limiting force and translation speed at the moving origin -/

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

theorem Compare.at_limit {f g : Field} {a : ℝ} {u : ℝ → ℝ}
    (h : Compare c f g) (p : Inside c s)
    (i : Tendsto (fun t => g t (u t)) atTop (𝓝 a)) :
    Tendsto (fun t => f t (u t)) atTop (𝓝 a) := by
  have j := (h.err.at_label p u).add i
  simpa only [sub_add_cancel,zero_add] using j

theorem Compare.reverse_limit {f g : Field} {a : ℝ} {u : ℝ → ℝ}
    (h : Compare c f g) (p : Inside c s)
    (i : Tendsto (fun t => f t (u t)) atTop (𝓝 a)) :
    Tendsto (fun t => g t (u t)) atTop (𝓝 a) := by
  have j := i.sub (h.err.at_label p u)
  simpa only [sub_sub_cancel,sub_zero] using j

variable {b : ℝ}

theorem Aligned.force (h : Aligned c b) (p : Inside c s) :
    Tendsto (fun t => forceN c t (offset c t)) atTop (𝓝 (baseF b)) := by
  have j := p.compare_κ.reverse_limit (u:=offset c) p h.value
  exact p.compare_force.at_limit (u:=offset c) p ((j.pow 3).const_mul (5/18))

theorem Aligned.speed (h : Aligned c b) (p : Inside c s) :
    Tendsto (fun t => V c t (offset c t)) atTop (𝓝 (baseV b)) := by
  have i := p.compare_κ.reverse_limit (u:=offset c) p h.value
  have j := p.compare_κ₁.reverse_limit (u:=offset c) p (h.slope p)
  exact p.compare_V.at_limit (u:=offset c) p ((i.const_mul (5/6)).mul j)

theorem Aligned.velocity (h : Aligned c b) (p : Inside c s)
    {z : ℂ} (i : Tendsto (fun t => dir c t 0) atTop (𝓝 z)) :
    Tendsto (fun t => velocityN c t 0) atTop (𝓝
      ((-baseF b) • (Complex.I*z)+baseV b • z)) := by
  simp only [velocityN,zero_add]
  exact ((h.force p).neg.smul (i.const_mul Complex.I)).add ((h.speed p).smul i)
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Aligned.velocity
