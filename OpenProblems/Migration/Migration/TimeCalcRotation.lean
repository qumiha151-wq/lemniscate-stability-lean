import Migration.TimeCalcTrack

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Frame
open Block
variable {m n : ℕ} {p : Piece n m} (x : Frame) (a : Sample p)

/-- The two components of the error in (u+iv)' = iq'(u+iv). -/
def realError := (diff x.u).plus ((speed a.q unit).times (block x.v))
def imagError := (diff x.v).minus ((speed a.q unit).times (block x.u))

def turnsTest : Bool :=
  let l := x.realError a
  let r := x.imagError a
  Spin.anchor (point a.q unit 1) (point x.u base 1) (point x.v base 1) &&
    l.fits && r.fits && decide (l.cost+r.cost ≤ 1/10^10)

variable {a x} {δ : ℝ}

theorem rotation (h : a.Good δ) (e : x.turnsTest a = true) :
    Spin.Test (fun s => p.ang s 0) (read x.u) (read x.v) := by
  simp only [turnsTest,Bool.and_eq_true,decide_eq_true_eq] at e
  have phase : (fun s => p.ang s 0) = eval a.q unit := funext h.phase
  refine ⟨phase.symm ▸ smooth _ _,smooth _ _,smooth _ _,fun _ hs => h.bound hs,?_,?_⟩
  · simp only [read,h.phase,zero_eval]
    exact Spin.anchor_spec e.1.1.1
  · intro s hs
    rw [phase]
    have t := speed_spec a.q unit_pos
    have l := (diff_spec x.u).plus (t.times (read_spec x.v))
    have r := (diff_spec x.v).minus (t.times (read_spec x.u))
    apply (add_le_add (l.cap e.1.1.2 hs) (r.cap e.1.2 hs)).trans
    simpa only [realError,imagError,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
      Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr e.2

end Frame

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Frame.rotation
