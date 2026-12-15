import Migration.GaugeTranslate

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Square

/-- The raw angle leaves a fixed margin in its scaled third derivative.
The projected angle is not part of this condition. -/
structure BufferedAngle (r : ℝ) (f : ℝ → ℝ) : Prop extends Template r f where
  margin : ∀ x, |rootJet r f 3 x| ≤ 3-1/10^14

variable {f : ℝ → ℝ} {r R K : ℝ}

private theorem larger {x y : ℝ} (rp : 0 < r) (le : r ≤ R) (n : ℕ)
    (e : |x/r^n| ≤ y) : |x/R^n| ≤ y := by
  rw [abs_div,abs_of_pos (pow_pos rp n)] at e
  rw [abs_div,abs_of_pos (pow_pos (rp.trans_le le) n)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos rp n)
    (pow_le_pow_left₀ rp.le le n)).trans e

theorem BufferedAngle.expand (t : BufferedAngle r f) (rp : 0 < r) (le : r ≤ R) : BufferedAngle R f :=
  ⟨⟨t.smooth,t.per,fun x => larger rp le 1 (t.bend x),fun x => larger rp le 2 (t.slope x),
    fun x => larger rp le 3 (t.jet x),fun x => larger rp le 3 (t.drift x)⟩,
    fun x => larger rp le 3 (t.margin x)⟩

theorem BufferedAngle.nearby {D : Panel} {s : ℝ} (t : BufferedAngle r (D.f s))
    (hs : s ∈ Icc 0 D.S) (tiny : ‖centreDir D.f s‖ ≤ 1/10^18)
    (rp : 0 < r) (kp : 0 < K) (ratio : K ≤ 5/4*r) :
    Nearby D (D.profile K s) r K s := by
  refine ⟨ratio,?_,projected_third hs tiny rp t.toTemplate t.margin⟩
  intro φ _
  refine ⟨fun y => D.f s (y+φ),t.toTemplate.translate φ,fun x => ?_⟩
  rw [iteratedDeriv_comp_add_const,profile,mul_div_cancel₀ _ kp.ne']

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.BufferedAngle.expand
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.BufferedAngle.nearby
