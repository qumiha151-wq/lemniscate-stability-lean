import LengthGrowth.TwoEnds.AssembledLaw

/-! # Length-uniform field estimate and scaling of the initial data -/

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

namespace System
variable (U : System K l m η C D M N n)
variable (J : Correction U.right U.pulse K U.source B)

def cost (C D M N B : ℝ) :=
  max C B * max (2+2*responseCost D C) (2+2*price D M N)

theorem cost_nn (c : 0 ≤ C) (d : 0 ≤ D) (b : 0 ≤ M) (e : 0 ≤ N) :
    0 ≤ cost C D M N B :=
  mul_nonneg (c.trans (le_max_left _ _))
    (le_max_of_le_right (by have := price_nonneg d b e; positivity))

theorem max_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A*x+B*y ≤ max A B * (x+y) := by
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hy)

theorem combined (hl : 1 ≤ l) (c : 0 ≤ C) (d : 0 ≤ D) (b : 0 ≤ M) (e : 0 ≤ N)
    (r : 0 ≤ B) (g : Loads) (h : Targets) :
    PairBound (U.assemble J (g,h)) (cost C D M N B * (‖g‖ + ‖h‖ / sqrt l)) := by
  rw [U.assembled]
  refine (bound_add (U.R.bound _) (J.bound _) (by positivity)).enlarge ?_
  unfold cost
  rw [mul_assoc]
  exact (max_pair (norm_nonneg _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left ((U.solve_size hl d b e g h).trans
      (max_pair (norm_nonneg _) (by positivity))) (c.trans (le_max_left _ _)))

def constrained (hl : 1 ≤ l) (hm : 1 ≤ m) (c : 0 ≤ C) (d : 0 ≤ D)
    (b : 0 ≤ M) (e : 0 ≤ N) (r : 0 ≤ B) :
    Constrained a n l m η (cost C D M N B) (ReferenceLaw K l m) :=
  ⟨U.assemble J,U.domain J,U.equation J,U.initial J hl hm,U.combined J hl c d b e r⟩

end System
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.System.cost_nn
#print axioms LengthGrowth.TwoEnds.Closing.System.combined
#print axioms LengthGrowth.TwoEnds.Closing.System.constrained
