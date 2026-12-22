import Migration.Carrier.LongPeriod.SlowIndex

/-! # A slow operator-valued convolution passes through restriction without error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
  {E : Type*} [NormedAddCommGroup E] {x : ℤ → ℤ → E}
variable [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem line_series (N r : ℤ) (s : Mixed wt k wt j x)
    {C : ℝ} {P : ℤ → E →L[ℂ] F} (b : ∀ i z, ‖P i z‖ ≤ C * ‖z‖)
    {y : ℤ → ℤ → F} {q : ℤ} {w : F} (t : HasSum (fun l => y (slow N r q l) l) w)
    (u : ∀ m l, HasSum (fun i => P i (x (m-i) l)) (y m l)) :
    HasSum (fun i => P i (fold N r x (q-i))) w := by
  apply swap_series (p := fun l i => P i (x (slow N r q l-i) l))
    _ (fun l => u _ l) _ t
  · exact Summable.of_norm_bounded ((shifted_sum N r q s).mul_left C)
      (fun i => b i.2 _)
  intro i
  apply ((P i).hasSum (fold_sum N r s (q-i))).congr_fun
  intro l
  rw [slow_sub]
theorem line_multiplier (N r : ℤ) (s : Mixed wt k wt j x)
    {C : ℝ} {P : ℤ → E →L[ℂ] F} (b : ∀ i z, ‖P i z‖ ≤ C * ‖z‖)
    {y : ℤ → ℤ → F} (t : Mixed wt k wt j y)
    (u : ∀ m l, HasSum (fun i => P i (x (m-i) l)) (y m l)) (q : ℤ) :
    HasSum (fun i => P i (fold N r x (q-i))) (fold N r y q) :=
  line_series N r s b (fold_sum N r t q) u

theorem line_difference (N r : ℤ) (s : Mixed wt k wt j x)
    {C : ℝ} {P : ℤ → E →L[ℂ] F} (b : ∀ i z, ‖P i z‖ ≤ C * ‖z‖)
    {y z : ℤ → ℤ → F} (t : Mixed wt k wt j y) (v : Mixed wt k wt j z)
    (u : ∀ m l, HasSum (fun i => P i (x (m-i) l)) (y m l - z m l)) (q : ℤ) :
    HasSum (fun i => P i (fold N r x (q-i))) (fold N r y q - fold N r z q) :=
  line_series N r s b (y := y-z) ((fold_sum N r t q).sub (fold_sum N r v q)) u

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.line_multiplier
#print axioms MigrationGeometry.Carrier.LongPeriod.line_difference
