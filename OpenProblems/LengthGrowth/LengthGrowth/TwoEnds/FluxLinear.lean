import LengthGrowth.TwoEnds.FluxAlgebra

/-! # Integration by parts at the anchored center for a once differentiable perturbation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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


namespace Chart
variable {b j z r : ℝ} {K V W : ℝ → ℝ}

theorem partial_integration (h : ContDiff ℝ ∞ K) (hv : Continuous V) (hw : Continuous W)
    (hd : ∀ x ∈ Ioo 0 s, HasDerivAt V (W x) x) (hs : 0 ≤ s) :
    (∫ r in (0:ℝ)..s, 2*deriv K r*W r - 2*K r^3*V r) =
      2*(deriv K s*V s - deriv K 0*V 0) -
      2*(∫ r in (0:ℝ)..s, (deriv (deriv K) r + K r^3) * V r) := by
  have hp : ContDiff ℝ ∞ (deriv K) := (contDiff_infty_iff_deriv.mp h).2
  have hq : ContDiff ℝ ∞ (deriv (deriv K)) := (contDiff_infty_iff_deriv.mp hp).2
  let f := fun r => deriv (deriv K) r*V r + deriv K r*W r
  let g := fun r => (deriv (deriv K) r + K r^3) * V r
  have cf : Continuous f := (hq.continuous.mul hv).add (hp.continuous.mul hw)
  have cg : Continuous g := (hq.continuous.add (h.continuous.pow 3)).mul hv
  have e : (∫ r in (0:ℝ)..s, f r) = deriv K s * V s - deriv K 0 * V 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
      (hp.continuous.mul hv).continuousOn
      (fun x hx => ((hp.differentiable (by simp) x).hasDerivAt).mul (hd x hx))
      (cf.intervalIntegrable _ _)
  rw [← e,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((cf.intervalIntegrable _ _).const_mul _)
      ((cg.intervalIntegrable _ _).const_mul _)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp [f,g]
  ring

theorem linear_contact (h : ContDiff ℝ ∞ K) (hk : K 0 = 0)
    (hv : Continuous V) (hw : Continuous W)
    (hd : ∀ x ∈ Ioo 0 s, HasDerivAt V (W x) x) (hs : 0 ≤ s) :
    (-K s*W s - deriv K s*V s) + (K 0*W 0 + V 0*deriv K 0) +
      (∫ r in (0:ℝ)..s, 2*deriv K r*W r - 2*K r^3*V r) = linearPart K V W s := by
  rw [partial_integration h hv hw hd hs,linearPart,hk]
  ring

end Chart
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Chart.partial_integration
#print axioms LengthGrowth.TwoEnds.Motion.Chart.linear_contact
