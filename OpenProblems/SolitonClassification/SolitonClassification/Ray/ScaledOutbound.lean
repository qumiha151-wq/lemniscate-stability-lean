import SolitonClassification.Ray.StressTracking

/-! # Explicit errors for the scaled outgoing position and stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

def path (R t : ℝ) := x.X (R^3*t) / (R:ℂ)^3
def force (R t : ℝ) := x.S (R^3*t) / (R:ℂ)^6

end Shot

theorem time_mem {R t : ℝ} (r : 0 < R) (h : t ∈ Icc (0:ℝ) 1) : R^3*t ∈ Icc 0 (R^3) :=
  ⟨mul_nonneg (by positivity) h.1,mul_le_of_le_one_right (by positivity) h.2⟩

namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem outbound {x : Shot} {R : ℝ} (n : Near x (L^3) m) (z : Strip x L R q)
    (h : 2*L ≤ R) {t : ℝ} (i : t ∈ Icc (0:ℝ) 1) :
    ‖x.path R t - (t:ℂ)*unitDir (x.bearing R)‖ ≤ trackCost L/R^3 ∧
    ‖x.force R t‖ ≤ 2/R^4 := by
  have r : 0 < R := by linarith [b.base]
  have p : 0 < L := by linarith [b.base]
  have f : |x.F 0| ≤ 1 := (n.F 0 ⟨le_rfl,by positivity⟩).trans (by linarith [b.launch.small])
  have j := time_mem r i
  constructor
  · have e : x.path R t - (t:ℂ)*unitDir (x.bearing R) =
        (x.X (R^3*t) - ((R^3*t:ℝ):ℂ)*unitDir (x.bearing R))/(R:ℂ)^3 := by
      unfold Shot.path
      push_cast
      have nr : (R:ℂ) ≠ 0 := by exact_mod_cast r.ne'
      field_simp
    rw [e,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r]
    exact div_le_div_of_nonneg_right (z.tracking h f _ j) (by positivity)
  · rw [Shot.force,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r]
    apply (div_le_div_of_nonneg_right (b.stress n z _ j) (by positivity : 0 ≤ R^6)).trans
    exact le_of_eq (by field_simp)
end Bench

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Bench.outbound
