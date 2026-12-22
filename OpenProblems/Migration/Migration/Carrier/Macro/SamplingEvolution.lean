import Migration.Carrier.Macro.SamplingApproximation

/-! # Time sampling for integrated equations with a bounded continuous derivative -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem time_change {f g : Paths a b} (e : Evolves f (incl a b g)) (s t : Icc a b) :
    ‖f s - f t‖ ≤ ‖g‖ * dist s t := by
  have l := s.property.1.trans s.property.2
  have p : ∀ u : Icc a b, g u = liftPath l g u := fun u => (liftPath_eq l g u).symm
  rw [e,cumulative_incl p,cumulative_incl p,Subtype.dist_eq,Real.dist_eq]
  exact prim_bound l g

theorem time_sampling (T Y : E →L[ℂ] Paths a b)
    (h : ∀ x, Evolves (T x) (incl a b (Y x))) : Approximable T := by
  apply sample_approx
  intro ε e
  have n := norm_nonneg Y
  have v : 0 < ‖Y‖+1 := by positivity
  refine ⟨ε/(‖Y‖+1),div_pos e v,fun x s t p => ?_⟩
  have q : ‖Y‖*dist s t ≤ ε := by
    rw [lt_div_iff₀ v] at p
    linarith only [p,dist_nonneg (x:=s) (y:=t)]
  calc
    _ ≤ ‖Y x‖ * dist s t := time_change (h x) s t
    _ ≤ ‖Y‖*‖x‖ * dist s t := mul_le_mul_of_nonneg_right (Y.le_opNorm _) dist_nonneg
    _ ≤ ε * ‖x‖ := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right q (norm_nonneg _)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.time_sampling
