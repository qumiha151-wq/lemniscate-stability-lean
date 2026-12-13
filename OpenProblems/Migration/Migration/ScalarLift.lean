import Migration.ScalarTest
import Migration.ScalarTop

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace AngularPiece


open Twin

namespace AllPass
variable {F : ℕ → AngularPiece}

theorem lower (h : AllPass F) {i : ℕ} (hi : i ≤ 453) {s : ℝ} (hs : s ∈ Icc 0 (F i).S) :
    15/2 ≤ (F i).radius (right F 453 i) s := by
  have b := (F i).pull_bound (row i).E (valid hi).1 hs
  norm_num at b
  have a := (abs_le.mp (h.log_estimate hi hs)).1
  unfold radius
  linarith only [a,b,Real.add_one_le_exp ((F i).logScale (right F 453 i) s)]

theorem final_scale (h : AllPass F) : (panels F 453 0).ρ 0 ≤ 19/2 := by
  have a := (abs_le.mp (h.log_estimate (i:=0) (by decide) (s:=0)
    ⟨le_rfl,(F 0).size.le⟩)).2
  rw [pull_zero,Twin.ending.1] at a
  norm_num at a
  let z := (F 0).logScale (right F 453 0) 0
  have zle : z ≤ 3/20 := by unfold z; linarith only [a]
  have hneg := Real.add_one_le_exp (-z)
  rw [Real.exp_neg] at hneg
  have bound : (17:ℝ)/20 ≤ (Real.exp z)⁻¹ := by linarith only [hneg,zle]
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at bound
  change 8 * Real.exp z ≤ 19/2
  linarith only [bound]

theorem top (h : AllPass F) (hp : (F 0).f 0 = Fejer.endAngle) :
    ∀ x, ((panels F 453 0).Y 0 x).im ≤ -(7/1000) :=
  Fejer.top_scalar (panels F 453 0) hp
    (c:=(F 0).center (right F 453 0) 0) rfl h.barrier.height

theorem bend (h : AllPass F) {i : ℕ} (hi : i ≤ 453)
    (sm : ∀ s ∈ Ioc 0 (F i).S, ‖centreDir (F i).f s‖ ≤ 1/10)
    (sl : ∀ s ∈ Ioc 0 (F i).S, ∀ x ∈ Icc 0 period, |deriv ((F i).f s) x| ≤ 370) :
    (panels F 453 i).Bending :=
  fun s hs => (panels F 453 i).coarse_energy (h.lower hi (Ioc_subset_Icc_self hs))
    (sm s hs) (sl s hs)

end AllPass

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.lower
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.final_scale
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.top
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.bend
