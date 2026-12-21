import LengthGrowth.TwoEnds.ReadingDerivative

/-! # The orientation of both measurements for an arbitrary integer turning number -/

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

abbrev Data := H × H

def align (n : ℤ) : Targets →L[ℝ] Targets :=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (cos (n*π) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem align_apply (n : ℤ) (z : Targets) : align n z = (-z.1,cos (n*π)*z.2) := rfl

theorem align_bound (n : ℤ) (z : Targets) : ‖align n z‖ ≤ ‖z‖ := by
  rw [align_apply,Prod.norm_def]
  refine max_le ?_ ?_
  · rw [norm_neg]
    exact norm_fst_le z
  · rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans (norm_snd_le z)

/-- Perturbations in the negative arm use the outward coordinate
but carry the original signed value of the perturbation. -/
def constraints (a : Profile) (n : ℤ) (m l : ℝ) (u : Data) : Targets :=
  read l (truncated a l) u.1 + align n (read m (truncated a m) (-u.2)) - (n*π,0)

def error (a : Profile) (n : ℤ) (m l : ℝ) (u : Data) : Targets :=
  rem l (truncated a l) u.1 + align n (rem m (truncated a m) (-u.2))

def beta (n : ℤ) (p : Differential l D (truncated a l))
    (q : Differential m D (truncated a m)) : Data →L[ℝ] Targets :=
  p.B.coprod (-(align n).comp q.B)

theorem beta_apply (n : ℤ) (p : Differential l D (truncated a l))
    (q : Differential m D (truncated a m)) (u : Data) :
    beta n p q u = value l (truncated a l) u.1 - align n (value m (truncated a m) u.2) := by
  rw [← p.formula,← q.formula,sub_eq_add_neg]
  rfl

theorem beta_norm (n : ℤ) (p : Differential l D (truncated a l))
    (q : Differential m D (truncated a m)) (d : 0 ≤ D) :
    ‖beta n p q‖ ≤ (1+D) * (sqrt l + sqrt m) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [beta_apply,← p.formula,← q.formula,mul_add (1+D),add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((align_bound n _).trans ?_))
  · exact (p.B.le_of_opNorm_le p.bound _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) (by positivity))
  exact (q.B.le_of_opNorm_le q.bound _).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le u) (by positivity))

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.beta_apply
#print axioms LengthGrowth.TwoEnds.Closing.beta_norm
