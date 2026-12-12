import LengthGrowth.ActualFlow.ArcOrigin
import LengthGrowth.ActualFlow.ArcTail
import LengthGrowth.ActualFlow.ArcTruncate
import LengthGrowth.ActualFlow.ArcSelect

/-! The truncated stationary solution has an exponentially small initial
position defect. It fits in half of any fixed admissible 1/R ball. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter Corrector

theorem base_small {a : Profile} (ha : Matching.Front a) {ρ : ℝ} (hp : 0 < ρ) :
    ∀ᶠ R : ℝ in atTop, |position R (truncated a R)| ≤ ρ / (2 * R) := by
  have hc : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  filter_upwards [eventually_ge_atTop (896:ℝ),eventual_small hp] with R hr h
  have hR : 1 ≤ R := by linarith
  have tri (x y : ℝ) : |x| ≤ |y| + |x-y| := by
    have he := abs_add_le y (x-y)
    rwa [add_comm y,sub_add_cancel] at he
  refine (tri _ (position R a.k)).trans ?_
  exact (add_le_add (position_decay ha (by linarith))
    ((position_lip hR (truncated_cont a R) hc).trans
      (mul_le_mul_of_nonneg_left (truncation_difference ha hr) (by linarith)))).trans h

def closingInput (R : ℝ) (k : ℝ → ℝ) (g : Forcing) : Input := (g,0,-position R k)

theorem closing_size (R : ℝ) (k : ℝ → ℝ) (g : Forcing) :
    magnitude R (closingInput R k g) = Real.sqrt R * ‖g‖ + |position R k| := by
  simp [magnitude,closingInput,Prod.norm_def]

theorem closing_small {R ρ : ℝ} {k : ℝ → ℝ} {g : Forcing}
    (hk : |position R k| ≤ ρ / (2 * R)) (hg : Real.sqrt R * ‖g‖ ≤ ρ / (2 * R)) :
    Admissible R ρ (closingInput R k g) := by
  rw [Admissible,closing_size]
  refine (add_le_add hg hk).trans_eq ?_
  rw [← add_div,← two_mul, mul_div_mul_left _ _ (two_ne_zero' ℝ)]


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.base_small
#print axioms LengthGrowth.RotatingFront.Rows.Join.closing_small
