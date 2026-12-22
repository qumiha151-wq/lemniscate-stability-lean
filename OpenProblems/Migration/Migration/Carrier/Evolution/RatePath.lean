import Migration.Carrier.Evolution.CommonBounds

/-! # The coefficient paths of the rate have summable weighted supremum norms -/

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

def multiplier (_g : Clock A B a b σ) (n : ℤ) : Paths a b :=
  ⟨fun t => coef c (σ*t) n,(h.coef_cont n).comp (continuous_const.mul continuous_subtype_val)⟩

theorem multiplier_norm (k : ℕ) :
    Majorant k (fun n => ‖h.multiplier g n‖) := by
  obtain ⟨C,p,d⟩ := h.coefficient_bound k
  refine ⟨fun _ => norm_nonneg _,?_⟩
  apply (kernel_sum.mul_left C).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (wt_pos n).le k) (norm_nonneg _))
  intro n
  exact path_weight (pow_nonneg (wt_pos _).le _) (mul_nonneg p.le (kernel_nn _))
    (fun t => d _ (g.range t t.property) n)

theorem multiplier_sum : Summable (fun n => ‖h.multiplier g n‖) :=
  (h.multiplier_norm g 0).total

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.multiplier_norm
#print axioms MigrationGeometry.Carrier.Evolution.Rate.multiplier_sum
