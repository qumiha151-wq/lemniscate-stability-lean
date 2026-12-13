import Migration.LocalFinal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace LocalRate


def slackS : Series := [(0,0,1),(2,0,-1)]

/-- A pair of auxiliary squares may absorb oscillatory coefficients.
Neither a mesh nor nonvanishing of the tested function is required. -/
def padded (p a b : Series) : Series :=
  sqS (reS p) ++ sqS (reS a) ++ prodS slackS (sqS (reS b))

def Bounded (p : Series) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∃ a b, sizeS (padded p a b) ≤ M^2

theorem padded_eval (p a b : Series) (y x : ℝ) :
    realVal (padded p a b) y x =
      realVal p y x ^ 2 + realVal a y x ^ 2 + (1-y^2) * realVal b y x ^ 2 := by
  have h : val slackS y x = ((1-y^2:ℝ):ℂ) := by
    simp [slackS,val,direction,sub_eq_add_neg]
  simp only [realVal,padded,val_append,sqS,val_prodS,h,val_reS,← Complex.ofReal_mul,
    ← Complex.ofReal_add,Complex.ofReal_re,sq]

theorem Bounded.bound {p : Series} {M : ℝ} (c : Bounded p M)
    {y : ℝ} (hy : |y| ≤ 1) (x : ℝ) : |realVal p y x| ≤ M := by
  obtain ⟨m,a,b,h⟩ := c
  apply le_of_sq_le_sq _ m
  rw [sq_abs]
  have e := (le_abs_self _).trans ((real_bound (padded p a b) hy x).trans h)
  rw [padded_eval] at e
  have q : 0 ≤ 1-y^2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2)
  exact (le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (mul_nonneg q (sq_nonneg _)))).trans e

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.padded_eval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.Bounded.bound
