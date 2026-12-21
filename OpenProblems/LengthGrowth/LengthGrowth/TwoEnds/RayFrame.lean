import LengthGrowth.TwoEnds.OuterHeight

/-! # Position relative to the central cut in each endpoint tangent frame -/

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

def locus := Winding.position M.X M.height

theorem Regular.locus_space (h : M.Regular) (t z : ℝ) :
    HasDerivAt (M.locus t) ((M.width t : ℂ) * Winding.spin (M.angle t z)) z := by
  apply (((h.spatial_X M t z).ofReal_comp).add
    ((h.height_space M t z).ofReal_comp.mul_const Complex.I)).congr_deriv
  rw [Winding.spin,Complex.exp_mul_I]
  push_cast
  ring

def rayCurvature (t δ : ℝ) (q : ℝ → ℝ) (z : ℝ) := δ*M.V t (q z)

def bearing (t δ : ℝ) (q : ℝ → ℝ) : ℂ :=
  (δ:ℂ) * Winding.spin (M.angle t (q 1))

def rayPlace (t δ : ℝ) (q : ℝ → ℝ) (z : ℝ) :=
  (δ:ℂ) * Winding.spin (-M.angle t (q 1)) * (M.locus t (q z) - M.locus t (q 0))

def rayTheta (t : ℝ) (q : ℝ → ℝ) (z : ℝ) := -M.angle t (q 1) + M.angle t (q z)

theorem bearing_norm (t : ℝ) (d : δ*δ = 1) (q : ℝ → ℝ) : ‖M.bearing t δ q‖ = 1 := by
  rw [bearing,norm_mul,spin_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    ← Real.sqrt_sq_eq_abs,sq,d,Real.sqrt_one]

theorem recover_ray (t : ℝ) (d : δ*δ = 1) (q : ℝ → ℝ) (z : ℝ) :
    M.bearing t δ q * M.rayPlace t δ q z = M.locus t (q z) - M.locus t (q 0) := by
  have b : (δ:ℂ) * δ = 1 := by exact_mod_cast d
  rw [bearing,rayPlace,← mul_assoc,mul_mul_mul_comm (δ:ℂ),b,one_mul,← spin_add,
    add_neg_cancel,show Winding.spin 0 = 1 by simp [Winding.spin],one_mul]

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Regular.locus_space
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.recover_ray
