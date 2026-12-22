import Migration.Carrier.Evolution.OperatorRows

/-! # The extended product response is the actual convolution on L¹ data -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}
namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ)

theorem product_series (ν : ℝ) (n : ℤ) (f : Data a b) :
    HasSum (fun m => h.multiplier g m * h.entry g ν (n-m) f)
      (h.productEntry g ν n f) := by
  obtain ⟨R,p⟩ := h.row_series g ν n
  have k : R f = h.productEntry g ν n f := by
    apply dense_identity R.continuous (h.productEntry g ν n).continuous _ f
    intro x
    ext t
    have y := (ContinuousMap.evalCLM ℂ (M := ℂ) t).hasSum (p (incl a b x))
    have d := h.response_product σ ν (start ν a b) (t:ℝ) n (liftPath_cont g.le x)
    rw [(h.agreements g ν n x t).2]
    apply y.unique
    apply d.congr_fun
    intro m
    rw [ContinuousMap.evalCLM_apply,ContinuousMap.mul_apply,(h.agreements g ν (n-m) x t).1]
    rfl
  exact k ▸ p f

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.product_series
