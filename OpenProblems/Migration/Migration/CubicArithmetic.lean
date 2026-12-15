import Migration.CubicFields

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive.Book
open LabelRate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem cost_real {C Z R M U d k a g q : ℝ}
    (pc : 0 < C) (pz : 0 < Z) (pr : 0 < R) (pu : 0 < U)
    (e : (8*M^4)^3 * (C+g) * (a*(Z*R^3)+d*g*185*k^3)^2 ≤
      (U^4)^3 * C * (q*(Z*R^3))^2) :
    (8*M^4/U^4)^3 * (1+g/C) * (a/C + d/Z*(g/C*(185*(k/R)^3)))^2 ≤ (q/C)^2 := by
  field_simp
  linarith only [e]

theorem step_real {C Z R d k q w t : ℝ}
    (pc : 0 < C) (pz : 0 < Z) (pr : 0 < R)
    (e : (2*(1000*Z*R^4)+1005*d*k^4)*(q+t)+1005*d*k^4*w ≤ 2*(1000*Z*R^4)*w) :
    let x := 1005/1000*(d/Z)*(k/R)^4
    (2+x)*(q/C+t/C) ≤ (2-x)*(w/C) := by
  dsimp only
  field_simp
  linarith only [e]

theorem wt_real {C U M z a o : ℝ} (pc : 0 < C) (pu : 0 < U)
    (e : z*U^4+8*M^4*a ≤ o*U^4) :
    z/C + (8*M^4/U^4)*(a/C) ≤ o/C := by
  field_simp
  linarith only [e]

theorem lower_real {C M o V g : ℝ} (pc : 0 < C) (pm : 0 < M)
    (e : o*M^4 ≤ 8*V^4*g) :
    o/C ≤ (8*V^4/M^4)*(g/C) := by
  field_simp
  linarith only [e]

end Archive.Book

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.cost_real
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.step_real
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.wt_real
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.lower_real
