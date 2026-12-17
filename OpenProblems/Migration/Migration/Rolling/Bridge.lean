import Migration.Rolling.Paths
import Migration.Rolling.Residual

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

def Scalar.unpack (x : Scalar) : Stats := ⟨x.deg,x.cap,x.val⟩
def mapPair (p : Pair) : StatsPair := (p.1.unpack,p.2.unpack)

variable (d m j k w : ℕ) (p q : Pair) (z : ℤ)

theorem val_map : mapPair (val z) = Fast.val z := rfl
theorem plus_map : mapPair (plus p q) = plusPair (mapPair p) (mapPair q) := rfl
theorem neg_map : mapPair (neg p) = minusPair (mapPair p) := rfl
theorem sub_map : mapPair (sub p q) = Fast.sub (mapPair p) (mapPair q) := rfl
theorem scale_map : mapPair (scale z p) = scalePair z (mapPair p) := by
  simp only [mapPair,scale,Scalar.unpack,Scalar.scale,scalePair,Stats.scalar,Stats.mul,
    zero_add]
theorem shift_map : mapPair (shift w j p) = shiftPair w j (mapPair p) := rfl
theorem attach_map : mapPair (attach p q) = FastTime.attach (mapPair p) (mapPair q) := rfl
theorem erase_map : mapPair (erase p) = FastTime.erase (mapPair p) := rfl
theorem delay_map : mapPair (delay w d j p) = Fast.delay w d j (mapPair p) := rfl
theorem wave_map : mapPair (wave w d m j p) = Fast.wave w d m j (mapPair p) := rfl
theorem edge_map : mapPair (edge d m z p) = Fast.edge width d m z (mapPair p) := by
  rw [edge,Fast.edge,plus_map,scale_map,scale_map,delay_map,wave_map]
theorem diagonal_map : mapPair (diagonal p) = Band.diagonal (mapPair p) := rfl
theorem joint_map : mapPair (joint p q) = Band.joint (mapPair p) (mapPair q) := rfl

theorem row_map (a : Packet) (n : ℕ) :
    mapPair (row a n m j) = a.row width n m j := by
  simp only [row,Packet.row,Packet.forward,Packet.backward,mul_one,one_mul]
  rfl

theorem charge_compact (p : Stats) : charge width (p.deg+1) p.val = Compact.charge 703 p := by
  rw [Compact.charge_eq,Lane.charge]
  exact charge_math 703 _ _

set_option exponentiation.threshold 1024 in
theorem test_eq (lim : ℕ) :
    test lim p = Compact.test ⟨703,lim⟩ (mapPair p) := by
  unfold test Compact.test
  rw [← charge_compact,← charge_compact]
  rfl


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.row_map
#print axioms Migration.Rolling.Numeric.test_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

def Aligned.cast (p : Aligned) : Compact.Aligned := ⟨p.off,mapPair p.pair⟩
def Bundle.cast (a : Bundle) : FastTime.Pieces :=
  ⟨mapPair a.bounds,a.high.cast,a.low.cast,a.mid.cast⟩

theorem Bundle.value_cast (a : Bundle) :
    mapPair a.value = FastTime.Pieces.value width a.cast := rfl

theorem Bundle.add_cast (a b : Bundle) :
    (a.add b).cast = FastTime.Pieces.merge width a.cast b.cast := rfl

theorem Bundle.both_cast (d m j : ℕ) (p : Pair) :
    (both d m j p).cast = FastTime.Pieces.wave d m j (mapPair p) := rfl

theorem Bundle.extra_cast (d m j : ℕ) (p : Pair) :
    (extra d m j p).cast = FastTime.Pieces.extra width d m j (mapPair p) := by
  simp only [extra,cast,FastTime.Pieces.extra,Fast.extra,sub,scale_map,
    plus_map,neg_map,wave_map,erase_map,parity,Aligned.cast,Aligned.add,shift_map]
  rfl

theorem tree_cast (r : ℕ) (xs : List Bundle) (hr : xs.length ≤ r) :
    (tree r xs).cast = FastTime.tree width (xs.map Bundle.cast) := by
  have head (a : List Bundle) : (a.headD Bundle.nil).cast = (a.map Bundle.cast).headD
      FastTime.Pieces.nil := by cases a <;> rfl
  induction r generalizing xs with
  | zero =>
    rw [FastTime.tree.eq_1,if_pos (by rw [List.length_map]; omega),tree,head]
  | succ r ih =>
    rw [tree,FastTime.tree.eq_1,List.length_map]
    split
    · exact head _
    · dsimp only
      rw [Bundle.add_cast,ih _ (by rw [List.length_take];omega),
        ih _ (by rw [List.length_drop];omega),List.map_take,List.map_drop]

theorem sum_cast {n : ℕ} (f : Fin n → Bundle) :
    mapPair (sum f) = FastTime.sum width (fun i => (f i).cast) := by
  rw [sum,Bundle.value_cast,tree_cast _ _ (by rw [List.length_ofFn]),
    List.map_ofFn,FastTime.sum]
  rfl

theorem line_cast {r : ℕ} (d : ℕ) (f : Fin (r+1) → Pair) :
    mapPair (lineData d f) = FastTime.lineData width d (fun i => mapPair (f i)) := by
  rw [lineData,plus_map,delay_map,sum_cast]
  simp only [Bundle.both_cast,FastTime.lineData]


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.tree_cast
#print axioms Migration.Rolling.Numeric.line_cast

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric

variable (d m j : ℕ) (p : Pair)

theorem step_map : mapPair (step d m p j) = Fast.step 0 d m (mapPair p) j := by
  induction j using Nat.twoStepInduction with
  | zero => rw [step,scale_map,delay_map,Fast.step]
  | one => rfl
  | more j ih _ => rw [step,plus_map,ih,wave_map,Fast.step]

theorem change_map :
    mapPair (change d m j p) = Compact.change 0 d m j (mapPair p) := by
  rw [Compact.change_eq,Fast.change,change,sub,scale_map,plus_map,scale_map,
    neg_map,scale_map,step_map,step_map]
  rfl

theorem bounds_map (xs : List Pair) :
    mapPair (bounds d m j xs) = FastTime.Rate.bounds d m j (xs.map mapPair) := by
  induction xs generalizing j with
  | nil => rfl
  | cons p ps ih =>
    rw [bounds,plus_map,ih,change_map,erase_map,List.map_cons,FastTime.Rate.bounds]

def State.cast (x : State) : FastTime.Rate.State :=
  ⟨mapPair x.lo,mapPair x.hi,mapPair x.constant,x.rows.map Bundle.cast⟩

theorem sweep_map (xs : List Pair) :
    (sweep d m j xs).cast = FastTime.Rate.sweep d m j (xs.map mapPair) := by
  induction xs generalizing j with
  | nil => rfl
  | cons p ps ih =>
    rw [sweep,List.map_cons,FastTime.Rate.sweep,← ih]
    simp only [State.cast,List.map_cons,Bundle.both_cast,plus_map,scale_map,parity,affine]

theorem rate_map (xs : List Pair) :
    mapPair (rate d m xs) = FastTime.Rate.fast width d m (xs.map mapPair) := by
  unfold rate FastTime.Rate.fast FastTime.Rate.raw
  dsimp only
  rw [attach_map,bounds_map,plus_map,delay_map,plus_map,Bundle.value_cast,
    tree_cast _ _ le_rfl,← sweep_map]
  rfl


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.sweep_map
#print axioms Migration.Rolling.Numeric.rate_map

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

namespace Numeric
set_option exponentiation.threshold 1024

variable (b : Slab) (n m d j k : ℕ)

theorem item_map (e : End) : mapPair (item e n j) = e.item n j := row_map _ _ _ _

theorem angle_map : mapPair (angle b j) = b.angle j := by
  simp only [angle,Slab.angle,plus_map,edge_map,sum_cast,Bundle.extra_cast,item_map,W,stride]

theorem even_map (f : ℕ → ℕ) : mapPair (even b f j) = b.even f j := by
  simp only [even,Slab.even,field,line_cast,row_map,W,stride]

theorem scalar_map : mapPair (scalar b) = b.scalar := by
  simp only [scalar,Slab.scalar,line_cast,val_map,FastTime.constant,W,stride]

theorem speed_map : mapPair (speed b) = b.speed := by
  simp only [speed,Slab.speed,plus_map,scale_map,delay_map,sub,neg_map,item_map,
    rate_map,List.map_ofFn,Function.comp_def,W,stride]

variable (v u g c dp : Pair)
theorem align_map : mapPair (align n j k v) = Fast.align width (stride n) j k (mapPair v) := rfl

theorem sq_map :
    mapPair (square n m v g) = Band.sq width (stride n) n m (mapPair v) (mapPair g) := by
  simp only [square,Band.sq,sub_map,diagonal_map,scale_map,align_map]
  rfl

theorem tension_map :
    mapPair (tension n m u g c dp) = Band.stress width (stride n) n m
      (mapPair u) (mapPair g) (mapPair c) (mapPair dp) := by
  simp only [tension,Band.stress,sub_map,scale_map,align_map,diagonal_map]
  rfl

theorem motion_map :
    mapPair (motion n m d v u g c dp) = Band.force width (stride n) n m d
      (mapPair v) (mapPair u) (mapPair g) (mapPair c) (mapPair dp) := by
  simp only [motion,Band.force,plus_map,sub_map,scale_map,align_map,joint_map]
  rfl

theorem sq_cast (lim : ℕ) : sq b lim = b.sq lim := by
  rw [sq,Slab.sq,test_eq,sq_map,angle_map,even_map]

theorem stress_cast (lim : ℕ) : stress b lim = b.stress lim := by
  rw [stress,Slab.stress,test_eq,tension_map,angle_map,even_map,scalar_map,even_map]

theorem force_cast (lim : ℕ) : force b lim = b.force lim := by
  rw [force,Slab.force,test_eq,motion_map,angle_map,angle_map,even_map,even_map,speed_map]


end Numeric

end Migration.Rolling
#print axioms Migration.Rolling.Numeric.sq_cast
#print axioms Migration.Rolling.Numeric.stress_cast
#print axioms Migration.Rolling.Numeric.force_cast
