import Migration.CubicWalk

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

theorem step_duration (i : ℕ) : LabelRate.h (453-i) = ((item i).d:ℝ)/(H:ℝ) := by
  simp [item,LabelRate.h,LabelRate.duration,H]

theorem unit_pos : 0 < (unitDen:ℝ) := by exact_mod_cast constants.2.2.2.1
theorem time_pos : 0 < (H:ℝ) := by exact_mod_cast constants.1
theorem k_pos : 0 < (K:ℝ) := by exact_mod_cast constants.2.1
theorem d_pos : 0 < (D:ℝ) := by exact_mod_cast constants.2.2.1

theorem radius_nums {u : Cubic} (a : 0 < upNum u) (b : 0 < lowNum u) :
    u.cap = 8*(D:ℝ)^4/(upNum u:ℝ)^4 ∧
    u.baseRadius = 8*(lowNum u:ℝ)^4/(D:ℝ)^4 := by
  have eq : (upNum u:ℝ) = 3990000000000-(u.peakNumerator:ℝ) := by
    unfold upNum at a ⊢
    have e : ((3990000000000-u.peakNumerator).toNat:ℤ) = 3990000000000-u.peakNumerator := by omega
    exact_mod_cast e
  have ef : (lowNum u:ℝ) = 3990000000000+(u.troughNumerator:ℝ) := by
    unfold lowNum at b ⊢
    have e : ((3990000000000+u.troughNumerator).toNat:ℤ) = 3990000000000+u.troughNumerator := by omega
    exact_mod_cast e
  have eu : 1-(u.peak+1/100)/4 = (upNum u:ℝ)/D := by
    rw [eq,Cubic.peak,D]
    push_cast
    ring
  have el : 1+(u.trough-1/100)/4 = (lowNum u:ℝ)/D := by
    rw [ef,Cubic.trough,D]
    push_cast
    ring
  rw [Cubic.cap,eu,div_pow,div_div_eq_mul_div,Cubic.baseRadius,el,div_pow,← mul_div_assoc]
  exact ⟨rfl,rfl⟩

theorem inc_correct {d : ℕ} {x y : ℤ} (z : incTest d x y) :
    3*((y:ℝ)-x)/10^12 + 1/50000 ≤ 2000000000*((d:ℝ)/H) := by
  have hp := time_pos
  have e : (3*((y:ℝ)-x)+20000000)*(H:ℝ) ≤ 2000000000*(d:ℝ)*10^12 := by
    unfold incTest at z
    exact_mod_cast z
  field_simp
  linarith only [e]

theorem root_eq (i : ℕ) : referenceRoot i = ((item i).k:ℝ)/K := by
  rw [referenceRoot,root_ticks]
  simp [item,K]

theorem mesh_correct {i : ℕ} (m : meshTest (item i) (Twin.row i).E = true) :
    referenceRoot i ≤ 263 ∧ IncrementBound (Twin.row i).E (LabelRate.h (453-i)) := by
  unfold meshTest at m
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true m
  rw [root_eq,step_duration]
  exact ⟨(div_le_iff₀ k_pos).mpr (by exact_mod_cast a),inc_correct b,inc_correct c,inc_correct d⟩

end Archive.Book

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.step_duration
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.radius_nums
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.mesh_correct
