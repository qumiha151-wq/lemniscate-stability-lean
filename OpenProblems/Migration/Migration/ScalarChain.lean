import Migration.ScalarPiece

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


variable (F : ℕ → AngularPiece) (n : ℕ)

/-- The angles are indexed in reverse time. The last piece starts from
the prescribed curve. No scalar seam values are additional inputs. -/
def trace : ℕ → Datum
  | 0 => seed
  | k+1 => (F (n-k)).finish (trace k)

def right (i : ℕ) := trace F n (n-i)
def span (i : ℕ) := (F i).elapsed (right F n i) (F i).S
def offset (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, span F n i

theorem right_end : right F n n = seed := by rw [right,Nat.sub_self,trace]

theorem right_step {i : ℕ} (hi : i < n) :
    right F n i = (F (i+1)).finish (right F n (i+1)) := by
  unfold right
  rw [show n-i = (n-(i+1))+1 by omega,trace,show n-(n-(i+1)) = i+1 by omega]

theorem offset_pos (j : ℕ) : 0 ≤ offset F n j :=
  Finset.sum_nonneg fun i _ => ((F i).elapsed_pos _ (F i).size).le

def panels (j : ℕ) : Panel :=
  (F j).panel (right F n j) (offset F n j) (offset_pos F n j)

theorem begins (i : ℕ) : (panels F n i).t 0 = offset F n i := by
  change offset F n i + (F i).elapsed _ 0 = _
  rw [elapsed_zero,add_zero]

theorem zero : (panels F n 0).t 0 = 0 := by rw [begins]; simp [offset]

theorem clocks (i : ℕ) : (panels F n i).Clock := (F i).clock _ _ _

theorem scale : (panels F n n).ρ (panels F n n).S = 8 := by
  change (F n).radius (right F n n) (F n).S = 8
  rw [radius_end,right_end]
  simp [seed]

theorem mean_end : (F n).center (right F n n) (F n).S = Complex.I*(9/40) := by
  rw [center_end,right_end]; rfl

theorem joins {i : ℕ} (hi : i < n) (he : (F i).f (F i).S = (F (i+1)).f 0) :
    (panels F n i).Joins (panels F n (i+1)) := by
  have r : (F i).radius (right F n i) (F i).S =
      (F (i+1)).radius (right F n (i+1)) 0 := by
    rw [radius_end, right_step F n hi]
    rfl
  have c : (F i).center (right F n i) (F i).S =
      (F (i+1)).center (right F n (i+1)) 0 := by
    rw [center_end,right_step F n hi]
    rfl
  refine ⟨r,he,?_,?_⟩
  · simp only [panels,panel,r,c,he]
  · rw [begins]
    change offset F n i + span F n i = _
    rw [offset,offset,Finset.sum_range_succ]

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.right_end
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.right_step
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.offset_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.begins
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.clocks
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.scale
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.mean_end
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.joins
