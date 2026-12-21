import LengthGrowth.TwoEnds.RayFrame

/-! # Affine signed rays with a horizontal final tangent -/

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

theorem Regular.ray_angle (h : M.Regular)
    (d : ∀ z, HasDerivAt q (δ*r/M.width t) z) (z : ℝ) :
    HasDerivAt (M.rayTheta t q) (r*M.rayCurvature t δ q z) z := by
  apply (((h.dangle M t (q z)).comp z (d z)).const_add _).congr_deriv
  rw [rayCurvature]
  have k := h.positive t
  field_simp

theorem Regular.ray_arc (h : M.Regular) (a : δ*δ = 1) (hr : 0 < r)
    (d : ∀ z, HasDerivAt q (δ*r/M.width t) z) :
    Winding.Arc r (M.rayCurvature t δ q) (M.rayPlace t δ q)
      (fun z => Winding.spin (M.rayTheta t q z)) := by
  refine ⟨hr,by simp [rayPlace],fun z => spin_norm _,?_,?_⟩
  · intro z
    have j := (h.locus_space M t (q z)).scomp z (d z)
    rw [Complex.real_smul] at j
    apply ((j.sub_const (M.locus t (q 0))).const_mul _).congr_deriv
    have g : (M.width t:ℂ) ≠ 0 := by exact_mod_cast (h.positive t).ne'
    have p : (δ:ℂ) * δ = 1 := by exact_mod_cast a
    rw [rayTheta,spin_add]
    push_cast
    field_simp
    linear_combination (r:ℂ) * Winding.spin (-M.angle t (q 1)) * Winding.spin (M.angle t (q z)) * p
  intro z
  have j := (spin_d (M.rayTheta t q z)).scomp z (h.ray_angle M d z)
  rw [Complex.real_smul] at j
  apply j.congr_deriv
  push_cast
  ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Regular.ray_arc
