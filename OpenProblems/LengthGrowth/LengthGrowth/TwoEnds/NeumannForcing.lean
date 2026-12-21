import LengthGrowth.TwoEnds.NeumannCoefficients

/-! # Separation of fourth order damping and two lower order sources -/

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

theorem parts (ξ t z : ℝ) :
    M.integrand ξ t z =
      -(M.width t)⁻¹^4 * ξ^4 * (M.V t z * cos (ξ*z)) +
        (M.lower t z * cos (ξ*z) + ξ * (M.upper t z * sin (ξ*z))) := by
  simp only [integrand,Green.low,lower,upper,div_eq_mul_inv]
  ring

theorem Regular.parts (k : M.Regular) (ξ t : ℝ) :
    M.rate ξ t = -(M.width t)⁻¹^4 * ξ^4 * M.mode ξ t + M.force ξ t := by
  have j := (continuous_const (y := ξ)).mul (continuous_id' (X := ℝ))
  have c := Real.continuous_cos.comp j
  have s := Real.continuous_sin.comp j
  have f := (k.curvature.uncurry_left t).mul c
  have a := ((k.lower M).uncurry_left t).mul c
  have b := ((k.upper M).uncurry_left t).mul s
  have m {g : ℝ → ℝ} (h : Continuous g) : Integrable g (endMeasure 1) :=
    h.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold rate mode force cosMode sinMode
  simp_rw [M.parts]
  rw [integral_add (f := fun z => -(M.width t)⁻¹^4 * ξ^4 * (M.V t z * cos (ξ*z)))
        (g := fun z => M.lower t z * cos (ξ*z) + ξ * (M.upper t z * sin (ξ*z)))
        ((m f).const_mul _) ((m a).add ((m b).const_mul _)),
    integral_add (f := fun z => M.lower t z * cos (ξ*z))
        (g := fun z => ξ * (M.upper t z * sin (ξ*z))) (m a) ((m b).const_mul _),
    integral_const_mul,integral_const_mul]

theorem Regular.mode (k : M.Regular) (ξ : ℝ) : Continuous (M.mode ξ) :=
  Weak.avg_cont (f := fun t z => M.V t z * cos (ξ*z))
    (k.curvature.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))

theorem Regular.force (k : M.Regular) (ξ : ℝ) : Continuous (M.force ξ) :=
  (Weak.avg_cont (f := fun t z => M.lower t z * cos (ξ*z))
    ((k.lower M).mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))).add
    (continuous_const.mul (Weak.avg_cont (f := fun t z => M.upper t z * sin (ξ*z))
      ((k.upper M).mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))))

theorem Regular.rate (k : M.Regular) (ξ : ℝ) : Continuous (M.rate ξ) := by
  simp_rw [show M.rate ξ = _ from funext (k.parts M ξ)]
  exact ((((k.width.inv₀ (fun t => (k.positive t).ne')).pow 4).neg.mul continuous_const).mul
    (k.mode M ξ)).add (k.force M ξ)

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Regular.parts
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Regular.rate
