import Migration.QuarterStressExpansion
import Migration.QuarterIntegerResidual

/-! The contraction test from eight center estimates. There is no
quantification over pairs of perturbed paths in the input data. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.PrimitiveBounds
open _root_.MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}
set_option maxHeartbeats 1300000

theorem Moments.primitive_near {a x : Spectrum h} (m : Moments a)
    (hx : size (x-a) ≤ 1/10000000) :
    ‖primitive (stressSpectrum x)‖ ≤ 1800000000 := by
  have aa : size (a-a) ≤ 1/10000000 := by
    rw [size,Quarter.encode_sub,sub_self,norm_zero]
    norm_num
  have d := m.primitive_change (m.near hx) (m.near aa)
  linarith only [norm_le_norm_sub_add (primitive (stressSpectrum x)) (primitive (stressSpectrum a)),d,m.stress,hx]

theorem Moments.rhs_change {a x y : Spectrum h} (m : Moments a)
    (hx : size (x-a) ≤ 1/10000000) (hy : size (y-a) ≤ 1/10000000) :
    ‖angleRhs x-angleRhs y‖ ≤ 19574137497600*size (x-y) := by
  have cx := m.near hx
  have cy := m.near hy
  have v : ‖tangentRate x-tangentRate y‖ ≤ 2048*size (x-y) :=
    (tangent_sub x y) ▸ first_bound (x-y)
  have w : ‖secondRate x-secondRate y‖ ≤ 4194304*size (x-y) :=
    (second_sub x y) ▸ second_bound (x-y)
  have s := size_nonneg (x-y)
  have p : ‖sqSlope x-sqSlope y‖ ≤ 2*966*2048*size (x-y) := by
    apply (product_change ..).trans
    apply (add_le_add (mul_le_mul cx.v v (norm_nonneg _) (by norm_num))
      (mul_le_mul v cy.v (norm_nonneg _) (by positivity))).trans_eq
    ring
  have first := m.primitive_change cx cy
  have ex : angleRhs x-angleRhs y =
      (-(5/2):ℝ) • (product (sqSlope x) (secondRate x)-product (sqSlope y) (secondRate y))
      + (product (tangentRate x) (primitive (stressSpectrum x)) -
         product (tangentRate y) (primitive (stressSpectrum y))) := by
    rw [smul_sub]
    exact add_sub_add_comm _ _ _ _
  rw [ex]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_neg (by norm_num : (-(5/2):ℝ)<0)]
  have one := (product_change ..).trans
    (add_le_add (mul_le_mul cx.p w (norm_nonneg _) (by norm_num))
      (mul_le_mul p cy.w (norm_nonneg _) (by positivity)))
  have two := (product_change ..).trans
    (add_le_add (mul_le_mul cx.v first (norm_nonneg _) (by norm_num))
      (mul_le_mul v (m.primitive_near hy) (norm_nonneg _) (by positivity)))
  linarith only [one,two]

end MigrationGeometry.RestartDuhamel.PrimitiveBounds

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel PrimitiveBounds PhysicalModes OneSided Quarter ExactInitial

theorem changeTest_of_moments (i : ℕ) (m : Moments (archivePath i)) : changeTest i := by
  intro x y hx hy
  have e : radius = 1/10000000 := by norm_num [radius]
  rw [e] at hx hy
  apply (m.rhs_change (x:=x) (y:=y) hx hy).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  norm_num [lipBudget,duration,width_dyadic]

theorem solution_of_grid_moments {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (grid : gridComparison) (m : ∀ i : ℕ, i<4 → Moments (archivePath i)) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Set.Icc (0:ℝ) duration) (u : Set.Icc (0:ℝ) (4*duration)),
        u.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z u-slice (archivePath i) t)‖≤budget (i+1) :=
  solution_of_physical_tests D ab per start (residualTest_of_grid grid)
    (fun i hi => changeTest_of_moments i (m i hi))

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.Moments.rhs_change
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.solution_of_grid_moments
