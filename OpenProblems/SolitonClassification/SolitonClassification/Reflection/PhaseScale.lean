import SolitonClassification.Reflection.ReflectionVariables

/-! # A smooth family of exact parameter and initial sequences -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def inverseSpan : Data ℝ where
  toFun := ENat.recTopCoe 0 (fun j => (span j)⁻¹)
  continuous_toFun := continuous_index (by
    simpa only [ENat.recTopCoe_natCast,ENat.recTopCoe_top] using! span_large.inv_tendsto_atTop)

theorem inverse_top : inverseSpan ⊤=0 := rfl
theorem inverse_fin (j : ℕ) : inverseSpan j=(span j)⁻¹ := rfl

def scales (v : ℝ × ℝ) : Data Scale := assemble (constant v.2,v.2 • inverseSpan)
def seeds (v : ℝ × ℝ) : Data State := constant (initial v.1)

theorem scales_zero (v : ℝ × ℝ) : scales v ⊤=(v.2,0) := by
  change (v.2,v.2*0)=(v.2,0)
  rw [mul_zero]

theorem scales_finite (v : ℝ × ℝ) (j : ℕ) : scales v j=(v.2,v.2/span j) := by
  rw [div_eq_mul_inv];rfl

theorem scales_cd : ContDiff ℝ ∞ scales := by
  unfold scales
  fun_prop

theorem seeds_cd : ContDiff ℝ ∞ seeds := by
  unfold seeds initial
  fun_prop

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.scales_cd
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.seeds_cd
