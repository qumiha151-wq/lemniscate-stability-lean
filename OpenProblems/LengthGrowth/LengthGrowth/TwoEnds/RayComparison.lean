import LengthGrowth.TwoEnds.RayArc

/-! # The phase in a moving end frame is recovered from curvature -/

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
variable {r δ : ℝ} {q : ℝ → ℝ}

theorem Regular.ray_control (h : M.Regular) {K : ℝ → ℝ} {P : ℝ → ℂ}
    (m : RoundEnd K P C) (a : δ*δ = 1) (hr : 0 < r)
    (d : ∀ z, HasDerivAt q (δ*r/M.width t) z)
    (f : ∀ z ∈ Icc (0:ℝ) 1, |M.rayCurvature t δ q z - K (r*z)| ≤ B) :
    Approximation K P C r B (M.rayCurvature t δ q) (M.rayPlace t δ q)
      (fun z => Winding.spin (M.rayTheta t q z)) := by
  have e : Continuous q := continuous_iff_continuousAt.mpr fun z => (d z).continuousAt
  have u : Continuous (M.rayCurvature t δ q) :=
    continuous_const.mul ((h.curvature.uncurry_left t).comp e)
  refine ⟨h.ray_arc M a hr d,m,u,?_,f⟩
  intro z
  have v : M.rayTheta t q 1 = 0 := by simp [rayTheta]
  rw [Winding.phase,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => h.ray_angle M d y) ((continuous_const.mul u).intervalIntegrable _ _),
    v,sub_zero]

theorem Regular.locus_cont (h : M.Regular) (t : ℝ) : Continuous (M.locus t) :=
  continuous_iff_continuousAt.mpr fun z => (h.locus_space M t z).continuousAt

@[simp] theorem locus_zero (t : ℝ) : M.locus t 0 = (M.elevation t:ℂ)*Complex.I := by
  simp [locus,Winding.position,height,Y]

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Regular.ray_control
