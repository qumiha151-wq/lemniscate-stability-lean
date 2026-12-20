import SolitonClassification.Cycles.StandardAngle

/-! # Align the ellipse using the peak direction of the stress -/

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

def orientTo (σ : ℝ) (z : ℂ) := if σ=1 then z else conj z

def aligned (p : Profile) (σ s : ℝ) :=
  orientTo σ (p.slow.Y s*conj (p.slow.e 0))

theorem aligned_eq (p : Profile) (σ s : ℝ) :
    aligned p σ s=orientTo σ (p.X (p.o+p.A*s)/(p.A:ℂ)*conj (p.slow.e 0)) := rfl

theorem peak_direction (p : Profile) : ‖p.slow.e 0‖=1 :=
  p.slow.e_unit (by rw [p.slow_peak];exact one_pos)

theorem orient_c (σ : ℝ) : Continuous (orientTo σ) := by
  unfold orientTo
  by_cases h : σ=1 <;> simp only [h,↓reduceIte]
  · exact continuous_id'
  · exact Complex.continuous_conj

theorem limit_formula {Y W : ℝ → ℂ} (a : Trace Y W) (e : Ellipse Y W)
    {σ : ℝ} (h : Ellipse.Signed Y W σ) (s : ℝ) :
    outline (ratio Y) s=orientTo σ (Y s*conj (axis W 0)) := by
  have m (z : ℂ) : z*companion W 0*conj (axis W 0)=z*D := by
    rw [e.initial,←mul_assoc,mul_assoc,Complex.mul_conj',axis_unit (e.live 0)]
    simp
  rw [outline,angle_read a e,(e.2.2.2.2.2.2 s).2.1,h.2,add_mul,
    mul_right_comm _ (↑(cos (angleFrom W 0 s)):ℂ),m,
    mul_comm (companion W 0),m]
  rcases h.1 with rfl|rfl <;> norm_num [orientTo,Oval.ellipse,← Complex.ofReal_sin,← Complex.ofReal_cos] <;> ring

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.peak_direction
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.limit_formula
