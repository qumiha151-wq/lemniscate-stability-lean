import Migration.TargetFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable (F : ℕ → AngularPiece) (n : ℕ) (b : ℂ)

def initial : Datum := ⟨0,b+(8:ℂ)*meanOffset ((F n).f (F n).S)⟩

/-- The angles are indexed in reverse time. The last piece starts from
the prescribed curve. No scalar seam values are additional inputs. -/
def trace : ℕ → Datum
  | 0 => initial F n b
  | k+1 => (F (n-k)).finish (trace k)

def right (i : ℕ) := trace F n b (n-i)
def span (i : ℕ) := (F i).elapsed (right F n b i) (F i).S
def offset (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, span F n b i

theorem right_end : right F n b n = initial F n b := by rw [right,Nat.sub_self,trace]

theorem right_step {i : ℕ} (hi : i < n) :
    right F n b i = (F (i+1)).finish (right F n b (i+1)) := by
  unfold right
  rw [show n-i = (n-(i+1))+1 by omega,trace,show n-(n-(i+1)) = i+1 by omega]

theorem offset_pos (j : ℕ) : 0 ≤ offset F n b j :=
  Finset.sum_nonneg fun i _ => ((F i).elapsed_pos _ (F i).size).le

def panels (j : ℕ) : Panel :=
  (F j).panel (right F n b j) (offset F n b j) (offset_pos F n b j)

theorem begins (i : ℕ) : (panels F n b i).t 0 = offset F n b i := by
  change offset F n b i + (F i).elapsed _ 0 = _
  rw [elapsed_zero,add_zero]

theorem zero : (panels F n b 0).t 0 = 0 := by rw [begins]; simp [offset]

theorem clocks (i : ℕ) : (panels F n b i).Clock := (F i).clock _ _ _

theorem scale : (panels F n b n).ρ (panels F n b n).S = 8 := by
  change (F n).radius (right F n b n) (F n).S = 8
  rw [radius_end,right_end]
  simp [initial]

theorem mean_end : (F n).center (right F n b n) (F n).S = b+(8:ℂ)*meanOffset ((F n).f (F n).S) := by
  rw [center_end,right_end]; rfl

theorem joins {i : ℕ} (hi : i < n) (he : (F i).f (F i).S = (F (i+1)).f 0) :
    (panels F n b i).Joins (panels F n b (i+1)) := by
  have r : (F i).radius (right F n b i) (F i).S =
      (F (i+1)).radius (right F n b (i+1)) 0 := by
    rw [radius_end, right_step F n b hi]
    rfl
  have c : (F i).center (right F n b i) (F i).S =
      (F (i+1)).center (right F n b (i+1)) 0 := by
    rw [center_end,right_step F n b hi]
    rfl
  refine ⟨r,he,?_,?_⟩
  · simp only [panels,panel,r,c,he]
  · rw [begins]
    change offset F n b i + span F n b i = _
    rw [offset,offset,Finset.sum_range_succ]

theorem base_point : (panels F n b n).b (panels F n b n).S = b := by
  have r : (F n).radius (right F n b n) (F n).S = 8 := scale F n b
  change atOrigin ((F n).f (F n).S) ((F n).radius _ (F n).S) ((F n).center _ (F n).S) = b
  rw [atOrigin,r,mean_end,Complex.ofReal_ofNat,add_sub_cancel_right]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.right_end
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.right_step
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.offset_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.begins
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.clocks
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.scale
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.mean_end
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.joins
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.base_point
