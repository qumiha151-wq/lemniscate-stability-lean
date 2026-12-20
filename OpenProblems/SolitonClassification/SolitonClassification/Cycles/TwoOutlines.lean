import SolitonClassification.Cycles.CountLimit

/-! # The two image limits have different radial ranges -/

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
theorem ellipse_norm_sq (a θ : ℝ) :
    ‖Oval.ellipse a θ‖^2=D^2*(sin θ^2+a^2*cos θ^2) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Oval.ellipse,-Complex.ofReal_sin,-Complex.ofReal_cos]
  ring

theorem on_circle (θ : ℝ) : ‖Oval.ellipse 1 θ‖=D := by
  apply (sq_eq_sq₀ (norm_nonneg _) D_pos.le).mp
  simp only [ellipse_norm_sq,one_pow,one_mul,sin_sq_add_cos_sq,mul_one]

theorem different_images : range (Oval.ellipse 1)≠range (Oval.ellipse target) := by
  intro e
  obtain ⟨x,h⟩ := (show Oval.ellipse target 0∈range (Oval.ellipse 1) by
    rw [e];exact mem_range_self _)
  have s := on_circle x
  rw [h] at s
  have k := ellipse_norm_sq target 0
  simp only [s,sin_zero,cos_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,one_pow,mul_one,zero_add] at k
  exact (mul_lt_of_lt_one_right (pow_pos D_pos 2) target_sq).ne k.symm

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.on_circle
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.different_images
