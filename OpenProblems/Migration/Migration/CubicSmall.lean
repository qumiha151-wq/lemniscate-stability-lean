import Migration.CubicCertified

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

theorem ticket_peak : tickets.all (fun v => decide (100000*195*v.a ≤ unitDen)) = true := by
  decide +kernel

theorem peak_allowance {i : ℕ} (hi : i ≤ 453) : 195*(accounts i).A ≤ 1/100000 := by
  have ti : i < tickets.length := by rw [ticket_count]; omega
  have le : 100000*195*tickets[i].a ≤ unitDen :=
    of_decide_eq_true (List.all_eq_true.mp ticket_peak _ (List.getElem_mem ti))
  change 195*((readAt tickets i).a/unitDen:ℝ) ≤ _
  rw [readAt,List.getElem?_eq_getElem ti,Option.getD_some,← mul_div_assoc,
    div_le_div_iff₀ unit_pos (by norm_num),one_mul]
  rw [mul_comm _ (100000:ℝ),← mul_assoc]
  exact_mod_cast le

end Archive.Book
namespace Archive

def logFit (i : ℕ) (s : ℝ) := (Twin.row i).E.eval (1-s/LabelRate.h (453-i))

theorem exp_bounds {i : ℕ} (hi : i ≤ 453) {s : ℝ} (hs : s ∈ Icc 0 (LabelRate.h (453-i))) :
    1/2 ≤ Real.exp (logFit i s) ∧ Real.exp (logFit i s) ≤ 2 := by
  have p := LabelRate.h_pos (453-i) (by omega)
  have x : 1-s/LabelRate.h (453-i) ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one p).mpr hs.2),sub_le_self _ (div_nonneg hs.1 p.le)⟩
  unfold logFit
  constructor
  · apply le_trans _ (Real.add_one_le_exp _)
    have h := (Twin.row i).E.bound (Twin.valid hi).1 x
    norm_num at h
    linarith only [h]
  · rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    exact ((Twin.row i).E.eval_le_peak x).trans
      ((Twin.row_peak hi).trans (by linarith only [Real.log_two_gt_d9]))

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.ticket_peak
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.peak_allowance
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.exp_bounds
