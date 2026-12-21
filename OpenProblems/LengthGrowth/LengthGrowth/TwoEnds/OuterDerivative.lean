import LengthGrowth.TwoEnds.OuterObservation

/-! # Identification of the second derivative from the weak row on a panel -/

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

open Arc Grid

theorem link_endpoint {f g p : ℝ → ℝ} (h : Link 1 f g)
    (c : ContinuousOn g (Icc 0 1)) (d : ContinuousOn p (Icc 0 1))
    (e : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (p s) (Icc 0 1) s) :
    g 1 = p 1 := by
  have k : g =ᵐ[volume.restrict (Icc (0:ℝ) 1)] p := by
    rw [← restrict_Ioo_eq_restrict_Icc,restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [h.rate,ae_restrict_mem (μ := volume) measurableSet_Ioc] with u j hu
    have a := Ioc_subset_Icc_self hu
    have b := uniqueDiffOn_Icc_zero_one u a
    exact (j.hasDerivWithinAt.derivWithin b).symm.trans ((e u a).derivWithin b)
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one k c d (right_mem_Icc.mpr zero_le_one)

theorem panel_endpoint {f g p q r : ℝ → ℝ} {P : Panel}
    (h : Tower 1 (P.J t) f g p q r)
    (c : ContinuousOn v (Icc 0 1))
    (e : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (P.J t s * v s) (Icc 0 1) s)
    (k : P.J t 1 ≠ 0) : p 1 = v 1 := by
  have j : Continuous (P.J t) :=
    continuous_const.sub (continuous_const.mul (χ_smooth.continuous_deriv (by simp)))
  have d : ContinuousOn p (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact h.two.ac.continuousOn
  exact mul_left_cancel₀ k (link_endpoint h.one (j.continuousOn.mul d) (j.continuousOn.mul c) e)

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.panel_endpoint
