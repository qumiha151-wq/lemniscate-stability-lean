import Migration.Rolling.Base
import Migration.Rolling.Lanes

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

def End.table (e : End) := (rawWave width bias e.x).data e.top
def End.item (e : End) (n j : ℕ) := (e.ord j).row width e.top n 1

namespace Slab
variable (b : Slab)
def angleData : Arc :=
  ⟨b.l.table,b.r.table,List.ofFn (fun i : Fin (b.m-1) => (b.tail i).table)⟩

def fields (f : ℕ → ℕ) : FieldRows b.m :=
  fun i => (rawWave width bias (f i)).data (b.n+1)
def piece : Piece b.n b.m := ⟨b.angleData,b.fields b.b,b.fields b.p,b.mean,b.d⟩

def angle (j : ℕ) :=
  let W := stride b.n
  plusPair (plusPair (Fast.edge width W b.m (-1) (b.l.item b.n j))
    (Fast.edge width W b.m 1 (b.r.item b.n j)))
    (FastTime.sum width (fun i : Fin (b.m-1) =>
      FastTime.Pieces.extra width W b.m i ((b.tail i).item b.n j)))

def speed :=
  let W := stride b.n
  plusPair (scalePair 4 (Fast.delay width W b.m (plusPair
    (b.l.item b.n 0) (minusPair (b.r.item b.n 0)))))
    (FastTime.Rate.fast width W b.m (List.ofFn
      (fun i : Fin (b.m-1) => (b.tail i).item b.n 0)))

def even (f : ℕ → ℕ) (j : ℕ) :=
  FastTime.lineData width (stride b.n) (fun i : Fin (b.m+1) =>
    ((packet width (b.n+1) bias (f i)).order width (b.n+1) 0 j).row width (b.n+1) (b.n+1) 0)

def scalar := FastTime.constant width (stride b.n) b.mean

def sq (lim : ℕ) := Compact.test ⟨703,lim⟩
  (Band.sq width (stride b.n) b.n b.m (b.angle 1) (b.even b.b 0))
def stress (lim : ℕ) := Compact.test ⟨703,lim⟩
  (Band.stress width (stride b.n) b.n b.m (b.angle 2) (b.even b.b 0)
    b.scalar (b.even b.p 1))
def force (lim : ℕ) := Compact.test ⟨703,lim⟩
  (Band.force width (stride b.n) b.n b.m b.d (b.angle 1) (b.angle 4)
    (b.even b.p 0) (b.even b.b 1) b.speed)
end Slab

end Migration.Rolling

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

theorem Ready.mono {w k n m : ℕ} (h : Ready w n k) (a : m ≤ n) : Ready w m k := by
  refine ⟨h.1,h.2.1,lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ 2) h.2.2⟩
  have l : 2*(m:ℤ)+1 ≤ 2*n+1 := by omega
  exact add_le_add_left (mul_le_mul (by omega)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 4) (by positivity))
    (by positivity) (by positivity)) 1

theorem baseline : Ready width 2499 bias := by unfold Ready width bias; decide +kernel

namespace Slab
variable {b : Slab}

def Shape (b : Slab) :=
  b.l.top ≤ b.n ∧ b.r.top ≤ b.n ∧ b.n+1 ≤ 2499 ∧ 0 < b.m

instance (b : Slab) : Decidable b.Shape := by unfold Shape; infer_instance

def flat (b : Slab) := Fast.all (fun i : Fin (b.m+1) => decide (extract width bias (b.p i) 0 = 0))

theorem get_tail (b : Slab) (i : Fin b.angleData.tail.length) :
    b.angleData.tail.get i = (b.tail i).table := by
  simp only [angleData,List.get_ofFn,Fin.val_cast]

theorem size (b : Slab) : b.angleData.tail.length = b.m-1 := List.length_ofFn

theorem Shape.ready (h : b.Shape) : Ready width b.n bias :=
  baseline.mono (Nat.le_of_succ_le h.2.2.1)

theorem Shape.space (h : b.Shape) (z : b.flat = true) : Fast.space b.piece = true := by
  simp only [Fast.space,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · change Fast.arcFits b.n b.m b.angleData = true
    simp only [Fast.arcFits,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨by rw [size,Nat.sub_add_cancel h.2.2.2],?_⟩,?_⟩,?_⟩
    · exact (Wave.fits _ _ _).trans (decide_eq_true h.1)
    · exact (Wave.fits _ _ _).trans (decide_eq_true h.2.1)
    · rw [Fast.all_iff]
      intro i
      rw [get_tail]
      exact (Wave.fits _ _ _).trans (decide_eq_true (Nat.le_refl _))
  · exact (Fast.all_iff _).mpr (fun i => (Wave.fits _ _ _).trans (decide_eq_true (Nat.le_refl _)))
  · exact (Fast.all_iff _).mpr (fun i => (Wave.fits _ _ _).trans (decide_eq_true (Nat.le_refl _)))
  · rw [flat,Fast.all_iff] at z
    rw [Fast.all_iff]
    intro i
    simp only [piece,fields,Wave.constant]
    exact z i

end Slab

end Migration.Rolling
#print axioms Migration.Rolling.baseline
#print axioms Migration.Rolling.Slab.Shape.space

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

theorem End.item_eq {e : End} {j n : ℕ} (h : Ready width n bias) (he : e.top ≤ n)
    (hj : j ≤ 4) :
    e.item n j = Compact.jetRow width n j e.table := by
  rw [item,ord,Compact.jetRow,table,Wave.jet_data,
    (h.mono he).pack _ le_rfl hj,((h.mono he).good _ le_rfl hj).row he]

namespace Slab.Shape
variable {b : Slab} (h : b.Shape)
include h

theorem angle {j : ℕ} (hj : j ≤ 4) :
    b.angle j = FastTime.angle width (stride b.n) b.n b.m j b.angleData := by
  unfold Slab.angle FastTime.angle
  dsimp only
  rw [End.item_eq h.ready h.1 hj,End.item_eq h.ready h.2.1 hj]
  have hl : b.angleData.l = b.l.table := rfl
  have hr : b.angleData.r = b.r.table := rfl
  rw [hl,hr,FastTime.sum,FastTime.sum,List.ofFn_congr b.size.symm]
  congr 4
  funext i
  rw [get_tail]
  exact congrArg (FastTime.Pieces.extra _ _ _ i) (End.item_eq h.ready le_rfl hj)

theorem speed :
    b.speed = FastTime.Rate.speed width (stride b.n) b.n b.m 0 b.angleData := by
  unfold Slab.speed FastTime.Rate.speed
  dsimp only
  rw [End.item_eq h.ready h.1 (by decide : 0 ≤ 4),
    End.item_eq h.ready h.2.1 (by decide : 0 ≤ 4)]
  have hl : b.angleData.l = b.l.table := rfl
  have hr : b.angleData.r = b.r.table := rfl
  rw [hl,hr,List.ofFn_congr b.size.symm]
  congr 3
  funext i
  rw [get_tail]
  exact End.item_eq h.ready le_rfl (by decide)

theorem even (f : ℕ → ℕ) :
    b.even f 0 = FastTime.even width (stride b.n) b.n (b.fields f) := by
  unfold Slab.even FastTime.even
  congr 1
  funext i
  have g := baseline.mono h.2.2.1
  rw [g.pack _ (by decide : 0 ≤ 1) (by decide : 0 ≤ 4),
    (g.good _ (by decide : 0 ≤ 1) (by decide : 0 ≤ 4)).row le_rfl]
  rfl

theorem slope (f : ℕ → ℕ) :
    b.even f 1 = FastTime.even width (stride b.n) b.n (slopeRows (b.fields f)) := by
  unfold Slab.even FastTime.even
  congr 1
  funext i
  have g := baseline.mono h.2.2.1
  rw [g.pack _ (by decide : 0 ≤ 1) (by decide : 1 ≤ 4),
    (g.good _ (by decide : 0 ≤ 1) (by decide : 1 ≤ 4)).row le_rfl]
  simp only [slopeRows,fields,Wave.order]
  exact congrArg (Compact.row _ _ _) (Wave.diff_data _ _ 0).symm

end Slab.Shape

end Migration.Rolling
#print axioms Migration.Rolling.End.item_eq
#print axioms Migration.Rolling.Slab.Shape.angle
#print axioms Migration.Rolling.Slab.Shape.speed
#print axioms Migration.Rolling.Slab.Shape.even
#print axioms Migration.Rolling.Slab.Shape.slope

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Slab
variable {b : Slab} {l : Band.Limits}

/-- Three independent tests imply all error estimates, including the
spatial derivative bound. Only the pointwise support test is shared. -/
theorem checks (h : b.Shape) (z : b.flat = true) (r1 : b.sq l.j = true)
    (r2 : b.stress l.h = true) (r3 : b.force l.z = true) :
    b.piece.Checks (l.errors 703 b.n) := by
  apply FastTime.Rate.sound
  simp only [FastTime.Rate.accepts,Bool.and_eq_true]
  refine ⟨⟨⟨h.space z,?_⟩,?_⟩,?_⟩
  · rw [sq,h.angle (by decide : 1 ≤ 4),h.even] at r1
    exact r1
  · rw [stress,h.angle (by decide : 2 ≤ 4),h.even,h.slope] at r2
    exact r2
  · rw [force,h.angle (by decide : 1 ≤ 4),h.angle (by decide : 4 ≤ 4),
      h.even,h.slope,h.speed] at r3
    exact r3

end Slab

end Migration.Rolling
#print axioms Migration.Rolling.Slab.checks
