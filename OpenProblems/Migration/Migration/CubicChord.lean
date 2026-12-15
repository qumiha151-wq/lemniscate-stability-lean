import Migration.CubicSheet

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive

open Twin
variable {a : Archive} {b : ℕ → Account} {q w : ℕ → ℝ} {small : a.Small}
  {i : ℕ} {s : ℝ}

variable {F : ℕ → AngularPiece}

/-- The angle error controls the open chord, before normal projection. -/
theorem Sheet.chord (z : Sheet b q w) (m : a.MomentsOK b) (h : AllPass (a.pieces small))
    (hi : i ≤ 453) (hs : s ∈ Icc 0 (a.pieces small i).S) :
    ‖centreDir (a.pieces small i).f s‖ ≤ (b i).G := by
  let F := a.pieces small
  have segmentCharge (j : ℕ) (hj : j ≤ 453)
      (start : ‖(F j).weightedMean (right F 453 j) (F j).S‖ ≤ (b j).incoming)
      (v : ℝ) (hv : v ∈ Icc 0 (F j).S) :
      ‖(F j).weightedMean (right F 453 j) v‖ ≤ (b j).outgoing j :=
    ((F j).weighted_bound (right F 453 j) (z.pos _ hj) (m.integral small hj)
      (fun _ hu => h.upper hj hu) hv).trans (add_le_add start le_rfl)
  have start (j : ℕ) (hj : j ≤ 453) :
      ‖(F j).weightedMean (right F 453 j) (F j).S‖ ≤ (b j).incoming := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have ini : ‖centreDir (F 453).f (F 453).S‖ ≤ 31/10^34 := by
        rw [centreDir_initial (a.raw small),norm_neg]
        exact discarded_le_1296e36.trans (by norm_num)
      rw [weightedMean,show (F 453).radius (right F 453 453) (F 453).S = 8 from scale F 453,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<8)]
      refine le_trans ?_ z.linked.start
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ini (by norm_num)
    | of_succ j hj ih =>
      have v := segmentCharge (j+1) hj ih 0 ⟨le_rfl,(F _).size.le⟩
      have seam : (F j).f (F j).S = (F (j+1)).f 0 := a.seams small j hj
      have e : centreDir (F j).f (F j).S = centreDir (F (j+1)).f 0 := by
        simp only [centreDir,seam]
      rw [weightedMean,e,radius_end,right_step F 453 hj]
      exact v.trans (z.linked.step j hj)
  have l := (segmentCharge i hi (start i hi) s hs).trans (z.balance i hi)
  have v := l.trans (mul_le_mul_of_nonneg_right (h.localLower hi hs) (z.tiny i hi).1)
  have pos := (F i).radius_pos (right F 453 i) s
  rw [weightedMean,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos] at v
  exact le_of_mul_le_mul_left v pos

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Sheet.chord
