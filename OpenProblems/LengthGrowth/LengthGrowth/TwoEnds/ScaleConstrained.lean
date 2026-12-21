import LengthGrowth.TwoEnds.ExactConstrained

/-! # The uniform reference length scale and the sharper initial-data estimate -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {K : ArmModel a}

variable {P Q : Loads → PairFields → Prop}

theorem reference_ends (h : |(n:ℝ)*π| ≤ R) :
    minusEnd n R ∈ Icc (R/2) (3*R/2) ∧ plusEnd n R ∈ Icc (R/2) (3*R/2) ∧
    plusEnd n R - minusEnd n R = n*π := by
  obtain ⟨p,q⟩ := abs_le.mp h
  unfold minusEnd plusEnd
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by ring⟩

theorem scale_bound (r : 1 ≤ R) (p : R/2 ≤ l) (g : Loads) (h : Targets) :
    ‖g‖ + ‖h‖ / sqrt l ≤ 2 * (‖g‖ + ‖h‖ / sqrt R) := by
  have u : 0 < R := by linarith
  have v : 0 < l := by linarith
  have e : sqrt R ≤ 2 * sqrt l := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt v.le]
    linarith
  have j : ‖h‖ / sqrt l ≤ 2 * (‖h‖ / sqrt R) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left e (norm_nonneg h)]
  linarith only [j,norm_nonneg g]

theorem scale_weaker (r : 1 ≤ R) (g : Loads) (h : Targets) :
    ‖g‖ + ‖h‖ / sqrt R ≤ sqrt R * ‖g‖ + ‖h‖ :=
  add_le_add (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr r))
    (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr r))

theorem Constrained.scaled (U : Constrained a n l m η C P)
    (r : 1 ≤ R) (p : R/2 ≤ l) (c : 0 ≤ C) (g : Loads) (h : Targets) :
    PairBound (U.S (g,h)) ((C*2)*(‖g‖ + ‖h‖ / sqrt R)) := by
  apply (U.bound g h).enlarge
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (scale_bound r p g h) c

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.reference_ends
#print axioms LengthGrowth.TwoEnds.Closing.scale_bound
#print axioms LengthGrowth.TwoEnds.Closing.scale_weaker
#print axioms LengthGrowth.TwoEnds.Closing.Constrained.scaled
