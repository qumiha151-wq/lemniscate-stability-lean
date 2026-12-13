import Migration.ScalarMigration
import Migration.ScalarGuide
import Migration.ScalarTotals
import Migration.ScalarPowers


noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false


open AngularPiece


namespace Archive
variable (a : Archive)

/-- Relate one pair of knots and the intervening higher time modes
to the two integer bounds. This is a finite Fourier comparison, with
no sampling of points in space or time. -/
structure Cover (j : ℕ) where
  S : Finset ℤ
  pos : ∀ k ∈ S, 0 < k
  A : Harmonic
  B : Harmonic
  V : Fin (a.tail j).length → Harmonic
  Q : Harmonic
  first : a.knot (j+1) = A.render S
  second : a.knot j = B.render S
  rest : ∀ l, (a.tail j).get l = (V l).render S
  template : Q.render S = Moments.template (model (modelIndex j))
  size : ∑ k ∈ S, ((k:ℝ)*A.majorant B V k)^2 ≤ (energyNum j:ℝ)/2^140
  gap : ∑ k ∈ S, (Harmonic.majorant (A.difference Q) (B.difference Q) V k)^2 ≤
    (distanceNum j:ℝ)/2^140

namespace Cover
variable {a} {j : ℕ} (w : a.Cover j)

theorem blend (s : ℝ) : a.p j s =
    (w.A.blend w.B w.V (LabelRate.h (453-j)) s).render w.S := by
  rw [p,w.first,w.second]
  funext x
  exact Harmonic.blend_eval _ _ w.S _ w.rest _ _ _

theorem size_le (hj : j ≤ 453) :
    ∑ k ∈ w.S, ((k:ℝ)*w.A.majorant w.B w.V k)^2 ≤ 1606 := by
  refine w.size.trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (totals hj).1

theorem gap_le (hj : j ≤ 453) :
    ∑ k ∈ w.S, (Harmonic.majorant (w.A.difference w.Q) (w.B.difference w.Q) w.V k)^2 ≤
      9/50 := by
  refine w.gap.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  exact_mod_cast (totals hj).2.1

include w

theorem integrated (hj : j ≤ 453) (s : ℝ) (hs : s ∈ Icc 0 (LabelRate.h (453-j))) :
    jetEn 1 (a.p j s) ≤ 42000 := by
  rw [w.blend]
  exact Harmonic.energy _ _ _ _ w.pos (w.size_le hj)
    (LabelRate.h_pos _ (by omega)) hs

theorem closed (hj : j ≤ 453) (s : ℝ) (hs : s ∈ Icc 0 (LabelRate.h (453-j)))
    (sm : ‖meanX (fun x => direction (Moments.template (model (modelIndex j)) x))‖ ≤ 1/15) :
    ‖centreDir (a.p j) s‖ ≤ 2/3 := by
  have z : centreDir (a.p j) s = meanX (fun x => direction (a.p j s x)) := by
    rw [centreDir,meanX,div_eq_inv_mul]
  rw [z,w.blend]
  rw [← w.template] at sm
  exact Harmonic.close _ _ _ _ w.Q w.pos (w.gap_le hj) sm (LabelRate.h_pos _ (by omega)) hs

end Cover
end Archive


end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Cover.blend
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Cover.size_le
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Cover.gap_le
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Cover.integrated
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Cover.closed
