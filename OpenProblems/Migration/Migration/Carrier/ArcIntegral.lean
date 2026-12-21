import Migration.Carrier.PeriodicSlice

/-! # Arclength integrals and Cauchy estimates at variable speed -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

theorem total_mix (c : Continuous f) (d : Continuous g) (x y : ℝ) :
    A.total (fun s => x * f s + y * g s) = x * A.total f + y * A.total g :=
  moment_mix A.cs c d x y

theorem total_add (c : Continuous f) (d : Continuous g) :
    A.total (fun s => f s + g s) = A.total f + A.total g := moment_add A.cs c d

theorem total_mul (x : ℝ) (f : ℝ → ℝ) :
    A.total (fun s => x * f s) = x * A.total f := by
  unfold total moment
  simp only [mul_left_comm (A.σ _) x]
  exact prim_scale _ _ _

theorem total_const (x : ℝ) : A.total (fun _ => x) = x * A.len := by
  simpa only [len,mul_one] using A.total_mul x (fun _ => 1)

theorem total_mono (c : Continuous f) (d : Continuous g)
    (h : ∀ s ∈ cell, f s ≤ g s) : A.total f ≤ A.total g :=
  intervalIntegral.integral_mono_on period_pos.le ((A.cs.mul c).intervalIntegrable _ _)
    ((A.cs.mul d).intervalIntegrable _ _) fun s u => mul_le_mul_of_nonneg_left (h s u) (A.reg s).le

theorem cauchy (c : Continuous f) (d : Continuous g) :
    A.total (fun s => f s * g s)^2 ≤
      A.total (fun s => f s^2) * A.total (fun s => g s^2) := by
  let w (f : ℝ → ℝ) (s : ℝ) := √(A.σ s) * f s
  have h (u v : ℝ → ℝ) : moment (w u) (w v) = A.total (fun s => u s * v s) := by
    unfold total moment w
    congr 1
    funext s
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (A.reg s).le]
  have a := moment_sq (f := w f) (g := w g) (A.cs.sqrt.mul c) (A.cs.sqrt.mul d)
  simpa only [mass,h,← sq] using a

theorem mean_square (c : Continuous f) :
    A.total f ^2 ≤ A.len * A.total (fun s => f s ^2) := by
  simpa only [len,one_mul,one_pow] using A.cauchy (continuous_const (y := (1:ℝ))) c

theorem total_d (h : Function.Periodic f (2*π)) (c : Continuous g)
    (d : ∀ s, HasDerivAt f (A.σ s * g s) s) : A.total g = 0 := by
  unfold total moment
  rw [prim_eq d (A.cs.mul c),show f (2*π) = f 0 by simpa only [zero_add] using h 0,sub_self]

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.cauchy
#print axioms MigrationGeometry.Carrier.Slice.total_d
