import SolitonClassification.Ray.SupportShot

/-! # A corrected angular flux with no support terms in its derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

def bend (s : ℝ) : ℝ := x.F s - x.k s ^ 3 / 2

theorem dbend (s : ℝ) :
    HasDerivAt x.bend (x.k s * x.G s - 3 / 2 * x.k s ^ 2 * x.v s) s := by
  unfold bend
  convert (x.dF s).sub (((x.dk s).pow 3).div_const 2) using 1 <;> try rfl
  push_cast
  ring

/-- Including the product k v in the quadratic term cancels k F. -/
def flux (β s : ℝ) : ℝ :=
  (x.θ s - β) * x.bend s - x.k s * x.v s -
  (x.G s + x.k s * x.v s) * (x.θ s - β) ^ 2 / 2

def loss (k v z : ℝ) : ℝ :=
  v ^ 2 / 2 + (v + 5 / 2 * k ^ 2 * z) ^ 2 / 2 +
    (1 / 2 - 27 / 8 * k ^ 4) * z ^ 2 + (v * z) ^ 2 / 2

theorem dflux (β s : ℝ) :
    HasDerivAt (x.flux β) (-loss (x.k s) (x.v s) (x.θ s - β)) s := by
  have dvk := (x.dk s).mul (x.dv s)
  have dz := (x.turn s).sub_const β
  unfold flux
  convert ((dz.mul (x.dbend s)).sub dvk).sub
    ((((x.dG s).add dvk).mul (dz.pow 2)).div_const 2) using 1 <;> try rfl
  dsimp [bend, loss]
  ring

theorem loss_lower {k : ℝ} (h : |k| ≤ 1/2) (v z : ℝ) :
    v ^ 2 / 2 + z ^ 2 / 4 ≤ loss k v z := by
  have a : k ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by
    simpa [show |k| ^ 4 = k ^ 4 from (Even.pow_abs (by decide : Even 4) k)] using pow_le_pow_left₀ (abs_nonneg k) h 4
  have b : 0 ≤ 1/2 - 27/8 * k ^ 4 - 1/4 := by linarith
  unfold loss
  linarith only [sq_nonneg (v + 5 / 2 * k ^ 2 * z), sq_nonneg (v*z),
    mul_nonneg b (sq_nonneg z)]

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.dflux
#print axioms ClosedSimilarity.Limits.Ray.Shot.loss_lower
