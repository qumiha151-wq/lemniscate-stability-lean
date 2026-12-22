import Migration.Carrier.Frequency.Synthesis

/-! # Integrate absolutely bounded series and products on the cell -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}

theorem avg_series {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {B : ι → ℝ}
    (c : ∀ i, Continuous (F i)) (b : ∀ i, ∀ x ∈ Icc (0:ℝ) (2*π), ‖F i x‖ ≤ B i)
    (u : Summable B) (s : ∀ x, HasSum (fun i => F i x) (f x)) :
    HasSum (fun i => avg (F i)) (avg f) := by
  apply HasSum.mul_left
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => B i)
  · exact fun i => (c i).aestronglyMeasurable
  · intro i
    apply Filter.Eventually.of_forall
    intro x hx
    rw [uIoc_of_le (by positivity : (0:ℝ) ≤ 2*π)] at hx
    exact b i x (Ioc_subset_Icc_self hx)
  · exact Filter.Eventually.of_forall fun _ _ => u
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun x _ => s x

theorem avg_product {z : ℤ → ℂ} {M : ℤ → ℝ → ℂ} (s : Summable (fun n => ‖z n‖))
    (c : Continuous g) (a : ∀ n, Continuous (M n)) (b : ∀ n x, ‖M n x‖ = 1)
    (t : ∀ x, HasSum (fun n => z n * M n x) (f x)) :
    HasSum (fun n => z n * avg (fun x => M n x * g x)) (avg (fun x => f x*g x)) := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 (2*π)) c.continuousOn
  let F (n : ℤ) (x : ℝ) := z n * (M n x * g x)
  have j (n) : Continuous (F n) := continuous_const.mul ((a n).mul c)
  have v (n) (x) (hx : x ∈ Icc 0 (2*π)) : ‖F n x‖ ≤ ‖z n‖ * C := by
    simp only [F,norm_mul,b,one_mul]
    exact mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _)
  have y (x) : HasSum (fun n => F n x) (f x*g x) := by
    simpa only [F,mul_assoc] using (t x).mul_right (g x)
  simpa only [F,avg_const_mul] using avg_series j v (s.mul_right C) y

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.avg_series
#print axioms MigrationGeometry.Carrier.Frequency.avg_product
