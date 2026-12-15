import Migration.SpinTestRotation

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem accuracy {x : ℝ} (h : |x| ≤ 3) : ‖direction x-turns x‖ ≤ 1/10^10 := by
  let z := (x:ℂ)*Complex.I
  have hv : ‖z‖ ≤ 3 := by simpa [z] using h
  have t := Complex.exp_bound' (x:=z) (n:=24) (by norm_num; linarith only [hv])
  apply t.trans
  have u := pow_le_pow_left₀ (norm_nonneg _) hv 24
  norm_num [Nat.factorial] at *
  linarith only [u]

theorem distance (u v : ℝ) (z : ℂ) :
    ‖(u:ℂ)+(v:ℂ)*Complex.I-z‖ ≤ |u-z.re|+|v-z.im| := by
  apply le_trans _ (norm_pair _ _)
  refine le_of_eq (congrArg norm ?_)
  rw [Complex.ofReal_sub,Complex.ofReal_sub]
  linear_combination Complex.re_add_im z

private theorem triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

structure Test (q u v : ℝ → ℝ) : Prop where
  dq : Differentiable ℝ q
  du : Differentiable ℝ u
  dv : Differentiable ℝ v
  phase : ∀ s ∈ Icc 0 1, |q s| ≤ 3
  anchor : |u 0-(turns (q 0)).re| + |v 0-(turns (q 0)).im| ≤ 1/10^10
  rate : ∀ s ∈ Icc 0 1, |deriv u s+deriv q s*v s|+|deriv v s-deriv q s*u s| ≤ 1/10^10

namespace Test
variable {q u v : ℝ → ℝ} (h : Test q u v)
include h

theorem uniform {s : ℝ} (hs : s ∈ Icc 0 1) : ‖combine u v s-turns (q s)‖ ≤ 1/10^9 := by
  have a : ‖combine u v 0-direction (q 0)‖ ≤ 2/10^10 := by
    apply (triangle _ (turns (q 0)) _).trans
    have z := (distance (u 0) (v 0) _).trans h.anchor
    rw [norm_sub_rev (turns (q 0))]
    exact (add_le_add z (accuracy (h.phase 0 (left_mem_Icc.mpr zero_le_one)))).trans (by norm_num)
  have b := unit_interval _ h.dq _ (fun s => (derivative h.du h.dv s).differentiableAt) a
    (fun t ht => (residual q u v h.du h.dv t).trans (h.rate t ht)) hs
  apply (triangle _ (direction (q s)) _).trans
  linarith only [b,accuracy (h.phase s hs),hs.2]

theorem factors {s : ℝ} (hs : s ∈ Icc 0 1) :
    |u s-(turns (q s)).re| ≤ 1/10^9 ∧ |v s-(turns (q s)).im| ≤ 1/10^9 := by
  have a := h.uniform hs
  have r := (Complex.abs_re_le_norm _).trans a
  have i := (Complex.abs_im_le_norm _).trans a
  simpa [combine] using And.intro r i

end Test

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.accuracy
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.Test.uniform
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Spin.Test.factors
