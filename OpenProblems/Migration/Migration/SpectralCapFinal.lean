import Migration.SpectralCapLaunch
import Migration.SpectralCapCorrection

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

set_option exponentiation.threshold 512
open Seed

theorem initial {p : Arc} (h : p.l = origin) (a : ℝ) :
    p.angle (a-Fine.alpha) 1 = phi a := by
  funext x
  rw [Arc.angle,Arc.pure,Arc.row_left,jet,h,start,Fine.exact_angle,phi]
  ring

theorem meet {p q : Arc} (h : p.l=q.r) (a : ℝ) :
    p.angle 0 1 = q.angle a 0 := by
  funext x
  simp only [Arc.angle,Arc.pure,Arc.row_left,Arc.row_right,h,zero_mul,mul_zero]

theorem initial_bound {a : ℝ} (h : Root a) (x : ℝ) :
    |iteratedDeriv 1 (phi a) x| ≤ 133 ∧
    |iteratedDeriv 3 (phi a) x| ≤ 1586100 := by
  let p : Arc := ⟨origin,origin,[]⟩
  have o : p.odd := ⟨origin_odd,origin_odd,fun i => Fin.elim0 i⟩
  have left : p.l = origin := rfl
  have t {n : ℕ} {b : Factor} {r : ℝ} (hn : 0 < n)
      (yes : b.accepts (jet origin n) = true)
      (q : (b.cost (jet origin n):ℝ)/unit + 1/2^210 ≤ r) :
      |iteratedDeriv n (phi a) x| ≤ r := by
    have acc : p.accepts b b n = true := Bool.and_eq_true_iff.mpr ⟨yes,yes⟩
    have budget : p.budget b b n = b.cost (jet origin n) := by
      simp [Arc.budget,Arc.costTail,p]
    rw [←initial left a]
    refine p.uniform hn o acc ⟨zero_le_one,le_rfl⟩ ?_ x
    rw [budget]
    exact (add_le_add le_rfl (Fine.enclosure h)).trans q
  exact ⟨t (by decide) accepts1 (by rw [cost1]; norm_num [unit]),
    t (by decide) accepts3 (by rw [cost3]; norm_num [unit])⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.initial
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.meet
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.initial_bound
