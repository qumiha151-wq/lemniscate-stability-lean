import Migration.Carrier.Frequency.SeriesMean

/-! # The product with a periodic multiplier acts by convolution on every Floquet fiber -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}

theorem cf_product (ξ : ℝ) (n : ℤ) (p : Cyclic f) (c : Continuous f) (u : Continuous g)
    (s : Summable (fun l => ‖cf 0 f l‖)) :
    HasSum (fun l => cf 0 f l * cf ξ g (n-l)) (cf ξ (fun x => f x * g x) n) := by
  have t := avg_product s (test_cont ξ n u) (mode_cont 0) (mode_norm 0)
    (synthesize p c s.of_norm)
  have b (l : ℤ) : (fun x => mode 0 l x * (conj (mode ξ n x) * g x)) =
      (fun x => conj (mode ξ (n-l) x) * g x) := by
    funext x
    rw [mul_left_comm,← mul_assoc,mode_shift]
  have a : (fun x => f x * (conj (mode ξ n x) * g x)) =
      (fun x => conj (mode ξ n x) * (f x * g x)) := by
    funext x
    rw [mul_left_comm]
  simp only [b,a] at t
  exact t

structure SmoothCell (f : ℝ → ℂ) : Prop where
  cyc : Cyclic f
  smooth : ContDiff ℝ ∞ f

theorem SmoothCell.fast (d : SmoothCell f) : Fast (cf 0 f) := smooth_fast d.cyc d.smooth

theorem SmoothCell.product (d : SmoothCell f) (u : Continuous g) (ξ : ℝ) (n : ℤ) :
    HasSum (fun l => cf 0 f l * cf ξ g (n-l)) (cf ξ (fun x => f x * g x) n) :=
  cf_product ξ n d.cyc d.smooth.continuous u d.fast.summable_norm

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.cf_product
#print axioms MigrationGeometry.Carrier.Frequency.SmoothCell.product
