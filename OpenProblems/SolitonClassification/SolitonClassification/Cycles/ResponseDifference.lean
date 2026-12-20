import SolitonClassification.Cycles.HalfResponse

/-! # Only the difference of short-time responses survives -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def halfMap (H : Start (ℝ × P) E → E) (p : ℕ → P) (c : ℕ → ℝ) :=
  shortMap H (fun n => ((c n)⁻¹,p n)) c

theorem response_diff {H K : Start (ℝ × P) E → E} {a : P} {z : E}
    {p : ℕ → P} {c : ℕ → ℝ} {x : ℕ → E}
    (s : ContDiffAt ℝ ∞ H ((0,0,a),z)) (t : ContDiffAt ℝ ∞ K ((0,0,a),z))
    (e : ∀ᶠ y in 𝓝 (a,z), H ((0,0,y.1),y.2)=K ((0,0,y.1),y.2))
    (l : Tendsto c atTop atTop) (m : Tendsto p atTop (𝓝 a)) (b : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => c n^2 • (halfMap H p c n (x n)-halfMap K p c n (x n)))
      atTop (𝓝 (response H a z-response K a z)) := by
  apply ((response_limit s l m b).sub (response_limit t l m b)).congr'
  filter_upwards [l.eventually (eventually_gt_atTop 0),(m.prodMk_nhds b).eventually e]
    with n i j
  rw [j,←smul_sub,sub_sub_sub_cancel_right,halfMap,halfMap,shortMap,shortMap,flow,flow,
    add_sub_add_left_eq_sub,←smul_sub,smul_smul,pow_two,mul_assoc,mul_inv_cancel₀ i.ne',mul_one]

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.response_diff
