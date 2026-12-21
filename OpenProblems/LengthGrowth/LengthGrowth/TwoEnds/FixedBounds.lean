import LengthGrowth.TwoEnds.FixedReadings

/-! # An initial constraint of size h still costs only h divided by the square root length -/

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

namespace Constrained
variable (R₁ : Constrained a n l m η C P) (T : PairFields →L[ℝ] Loads)

theorem fixed_bound (c : 0 ≤ C) (b : ‖T‖ * C ≤ 1/2)
    {g f : Loads} {h : Targets} (e : f - T (R₁.S (f,h)) = g) :
    PairBound (R₁.S (f,h)) (2*C * (‖g‖ + ‖h‖ / sqrt l)) := by
  have r := R₁.bound f h
  have j : ‖T (R₁.S (f,h))‖ ≤ 1/2 * (‖f‖ + ‖h‖ / sqrt l) := by
    refine (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left r.norm (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  have y : ‖f‖ ≤ ‖g‖ + ‖T (R₁.S (f,h))‖ :=
    (congrArg norm (sub_eq_iff_eq_add.mp e)).le.trans (norm_add_le _ _)
  apply r.enlarge
  rw [mul_comm 2 C,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (by linarith only [j,y]) c

include R₁ in
theorem transfer (c : 0 ≤ C) (b : ‖T‖ * C ≤ 1/2) (k : Shifts P Q T) :
    Nonempty (Constrained a n l m η (2*C) Q) := by
  obtain ⟨G,e⟩ := R₁.fixed_input T c b
  let H := G.prod (ContinuousLinearMap.snd ℝ Loads Targets)
  refine ⟨R₁.S.comp H,fun x => R₁.regular (H x),?_,fun g h => R₁.target (G (g,h)) h,
    fun g h => R₁.fixed_bound T c b (e g h)⟩
  intro g h
  have j := k _ _ (R₁.law (G (g,h)) h)
  rw [e] at j
  exact j

end Constrained
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.Constrained.fixed_bound
#print axioms LengthGrowth.TwoEnds.Closing.Constrained.transfer
