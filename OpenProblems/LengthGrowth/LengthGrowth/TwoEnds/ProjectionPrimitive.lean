import LengthGrowth.TwoEnds.NeumannRhs

/-! # Spatial integration by parts recovers the projected classical right hand side -/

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

theorem Solution.edge_rule (h : M.Solution) (ht : 0 < t) (ξ : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (M.edge ξ t)
      (M.width t * (M.rhs t z*cos (ξ*z) - M.integrand ξ t z)) z := by
  have k := Ioo_subset_Icc_self hz
  have j := Icc_mem_nhds hz.1 hz.2
  have c : HasDerivAt (fun y => cos (ξ*y)) (-(ξ/M.width t)*M.width t*sin (ξ*z)) z := by
    apply ((hasDerivAt_id' z).const_mul ξ).cos.congr_deriv
    rw [neg_mul (ξ/M.width t),div_mul_cancel₀ _ (h.positive t).ne']
    ring
  have b : HasDerivAt (fun y => sin (ξ*y)) (ξ/M.width t*M.width t*cos (ξ*z)) z := by
    apply ((hasDerivAt_id' z).const_mul ξ).sin.congr_deriv
    rw [div_mul_cancel₀ _ (h.positive t).ne']
    ring
  apply (Green.flux_rule (ξ/M.width t) (B₁ := fun y => sin (ξ*y)) (C₁ := fun y => cos (ξ*y))
    (h.spatial t ht.le z k |>.hasDerivAt j) ((h.dP M ht k).hasDerivAt j)
    ((h.derive M ht 2 k).hasDerivAt j) ((h.derive M ht 3 k).hasDerivAt j) c b).congr_deriv
  simp only [Green.top,rhs,integrand,Differential.generator,Green.low]
  ring

theorem Solution.edge_zero (h : M.Solution) (ht : 0 < t) (j : sin ξ = 0) :
    M.edge ξ t 0 = 0 ∧ M.edge ξ t 1 = 0 := by
  obtain ⟨p,q⟩ := h.flat t ht.le
  obtain ⟨u,v⟩ := h.odd M ht (show Odd 3 by decide)
  simp [edge,Green.flux,p,q,u,v,j]

theorem Solution.projected (h : M.Solution) (ht : 0 < t) (j : sin ξ = 0) :
    cosMode ξ (M.rhs t) = M.rate ξ t := by
  have c : Continuous (fun y => cos (ξ*y)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  have k : ContinuousOn (fun y => M.rhs t y * cos (ξ*y)) (Icc 0 1) :=
    (h.rhs_slice M ht).mul c.continuousOn
  have a := k.intervalIntegrable_of_Icc zero_le_one (μ := volume)
  have b := (h.toRegular.integrand M ξ t).intervalIntegrable 0 1 (μ := volume)
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (h.edge_cont M ht ξ) (fun _ hz => h.edge_rule M ht ξ hz)
    ((a.sub b).const_mul (M.width t))
  obtain ⟨p,q⟩ := h.edge_zero M ht j
  rw [p,q,sub_zero,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub a b,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one] at r
  exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (h.positive t).ne')

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.projected
