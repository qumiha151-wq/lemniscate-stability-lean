import Migration.Rolling.Values
import Migration.FastRateFinal
import Migration.AssemblyFinal
import Migration.Rolling.Base

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

/-- A dense row, with last index n and frequency step s. Row trees appear
in the mathematical interface only. No evaluator has to build them. -/
def line (s : ℕ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Table
  | 0,f,g => .entry (f 0) (g 0)
  | n+1,f,g => .join s (.entry (f 0) (g 0))
      (line s n (fun i => f (i+1)) (fun i => g (i+1)))

variable (s n : ℕ) (f g : ℕ → ℤ)

theorem line_extent : extent (line s n f g) = s*n := by
  induction n generalizing f g with
  | zero => simp [line,extent]
  | succ n ih => simp [line,extent,ih,Nat.mul_succ,add_comm]

theorem line_half : half (line 2 n f g) = line 1 n f g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [line,half,ih]

theorem line_odd : oddOffsets (line 2 n f g) = true := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp [line,oddOffsets,ih]

theorem line_ordered : Mass.ordered (line 2 n f g) = true := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp [line,Mass.ordered,Table.width,ih]

theorem line_fits (m : ℕ) : Fast.fits m (line 2 n f g) = decide (n ≤ m) := by
  simp [Fast.fits,line_odd,line_half,line_extent]

theorem skip_constant (k : ℤ) (hk : 0 < k) :
    Support.moment true k (line 2 n f g) = (0,0) := by
  induction n generalizing k f g with
  | zero => simp [line,Support.moment,hk.ne']
  | succ n ih =>
    rw [line,Support.moment,ih _ _ _ (by omega)]
    simp [Support.moment,hk.ne',Support.combineZ]

theorem line_constant : Support.moment true 0 (line 2 n f g) = (f 0,g 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [line,Support.moment,skip_constant _ _ _ _ (by decide)]
    simp [Support.moment,Support.combineZ]

theorem line_zero : Time.zeroRow (line s n f g) = 2*∑ i ∈ Finset.range (n+1), f i := by
  induction n generalizing f g with
  | zero => simp [line,Time.zeroRow]
  | succ n ih =>
    rw [line,Time.zeroRow,Time.zeroRow,ih,Finset.sum_range_succ' f (n+1)]
    ring

theorem line_mass : (line s n f g).mass = cost (n+1) f + cost (n+1) g := by
  induction n generalizing f g with
  | zero => simp [line,Table.mass,cost]
  | succ n ih =>
    rw [line,Table.mass,Table.mass,ih]
    unfold cost
    rw [Finset.sum_range_succ' (n:=n+1),Finset.sum_range_succ' (n:=n+1)]
    ring

theorem line_energy : ((line s n f g).energy:ℤ) = dot (n+1) f f + dot (n+1) g g := by
  induction n generalizing f g with
  | zero => simp [line,Table.energy,dot,sq]
  | succ n ih =>
    rw [line,Table.energy,Table.energy,Nat.cast_add,ih]
    simp only [Nat.cast_add,Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    unfold dot
    rw [Finset.sum_range_succ' (n:=n+1),Finset.sum_range_succ' (n:=n+1)]
    ring

end Migration.Rolling
#print axioms Migration.Rolling.line_extent
#print axioms Migration.Rolling.line_ordered
#print axioms Migration.Rolling.line_fits
#print axioms Migration.Rolling.line_constant
#print axioms Migration.Rolling.line_zero
#print axioms Migration.Rolling.line_mass
#print axioms Migration.Rolling.line_energy

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

variable (s n w : ℕ) (f g : ℕ → ℤ)

theorem cost_head : cost (n+1) f = (f 0).natAbs + cost n (fun i => f (i+1)) := by
  rw [cost,Finset.sum_range_succ',add_comm]
  rfl

theorem code_head : code w (n+1) f = f 0 + (code w n (fun i => f (i+1)) <<< w) := by
  rw [code,Finset.sum_range_succ',Int.shiftLeft_eq,code,Finset.sum_mul]
  simp only [mul_zero,pow_zero,mul_one,add_comm (f 0),Nat.mul_succ,pow_add,mul_assoc]

theorem line_direct (k : ℤ) (p : ℤ → ℤ → ℤ) :
    Table.direct w (fun _ => p) k (line s n f g) =
      ⟨s*n,cost (n+1) (fun i => p (f i) (g i)),code (w*s) (n+1) (fun i => p (f i) (g i))⟩ := by
  induction n generalizing f g k with
  | zero => simp [line,Table.direct,Stats.scalar,cost,code]
  | succ n ih =>
    rw [line,Table.direct,Table.direct,ih,cost_head (n+1),code_head (n+1)]
    simp [Stats.scalar,Stats.add,Stats.shift,Nat.mul_succ]

theorem direct_line :
    directPair w (line s n f g) =
      (⟨s*n,cost (n+1) f,code (w*s) (n+1) f⟩,
       ⟨s*n,cost (n+1) g,code (w*s) (n+1) g⟩) := by
  rw [directPair,line_direct,line_direct]

def reversed (w s n m : ℕ) (f : ℕ → ℤ) :=
    ∑ i ∈ Finset.range (n+1), f i * 2^(w*(m-s*i))

theorem reversed_head (m : ℕ) :
    reversed w s (n+1) m f = (f 0 <<< (w*m)) +
      reversed w s n (m-s) (fun i => f (i+1)) := by
  rw [reversed,Finset.sum_range_succ',add_comm,Int.shiftLeft_eq]
  simp only [mul_zero,tsub_zero,reversed,Nat.mul_succ,← Nat.sub_sub]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [show m-s*i-s=m-s-s*i by omega]

theorem mirror_line (m : ℕ) :
    Fast.mirror w m (line s n f g) =
      (⟨m,cost (n+1) f,reversed w s n m f⟩,
        ⟨m,cost (n+1) g,-reversed w s n m g⟩) := by
  induction n generalizing f g m with
  | zero =>
    simp [line,Fast.mirror,cost,reversed,shiftPair,Stats.scalar,Stats.shift,Int.shiftLeft_eq]
  | succ n ih =>
    rw [line,Fast.mirror,Fast.mirror,ih,cost_head (n+1),cost_head (n+1),
      reversed_head,reversed_head]
    simp [plusPair,shiftPair,Stats.scalar,Stats.add,Stats.shift,Int.shiftLeft_eq]
    exact add_comm _ _

theorem reversed_eq {m : ℕ} (h : s*n ≤ m) :
    reversed w s n m f =
      (code (w*s) (n+1) (fun i => f (n-i)) <<< (w*(m-s*n))) := by
  have e := code_reversed (w*s) (n+1) f
  simp only [Nat.add_sub_cancel] at e
  rw [Int.shiftLeft_eq,e,Finset.sum_mul,reversed]
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_assoc,← pow_mul,← pow_add,mul_assoc,← mul_add,
    Nat.mul_sub s n i]
  rw [show s*n-s*i+(m-s*n)=m-s*i by have u := Nat.mul_le_mul_left s h₁;omega]

end Migration.Rolling
#print axioms Migration.Rolling.direct_line
#print axioms Migration.Rolling.mirror_line
#print axioms Migration.Rolling.reversed_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

/-- Real and imaginary parts before the cut at the last frequency n. -/
structure Wave where
  re : ℕ → ℤ
  im : ℕ → ℤ

namespace Wave
variable (v : Wave) (n w a j : ℕ)

def data : Table := line 2 n v.re v.im

def step : Wave :=
  ⟨fun i => -((2*(i:ℤ)+a)*v.im i),fun i => (2*(i:ℤ)+a)*v.re i⟩

def order (v : Wave) (a : ℕ) : ℕ → Wave
  | 0 => v
  | j+1 => step (order v a j) a

theorem diff_line (k : ℤ) (f g : ℕ → ℤ) :
    SpectralCap.diff k (line 2 n f g) =
      line 2 n (fun i => -((2*(i:ℤ)+k)*g i)) (fun i => (2*(i:ℤ)+k)*f i) := by
  induction n generalizing f g k with
  | zero => simp [line,SpectralCap.diff]
  | succ n ih =>
    rw [line,SpectralCap.diff,SpectralCap.diff,ih,line]
    simp only [Nat.cast_zero,mul_zero,zero_add,neg_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    have t (i : ℕ) : 2*((i:ℤ)+1)+k = 2*i+(k+2) := by ring
    simp only [t]

theorem diff_data : SpectralCap.diff a (v.data n) = (v.step a).data n := diff_line n a _ _

theorem jet_data : jet (v.data n) j = (v.order 1 j).data n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [jet,ih,order]
    exact diff_data _ _ 1

theorem zero_data : Time.zeroRow (v.data n) = 2 * ∑ i ∈ Finset.range (n+1), v.re i :=
  line_zero _ _ _ _

theorem mass_data : (v.data n).mass = cost (n+1) v.re + cost (n+1) v.im :=
  line_mass _ _ _ _

theorem energy_data : ((v.data n).energy:ℤ) =
    dot (n+1) v.re v.re + dot (n+1) v.im v.im := line_energy _ _ _ _

theorem fits (m : ℕ) : Fast.fits m (v.data n) = decide (n ≤ m) := line_fits _ _ _ _

theorem ordered : Mass.ordered (v.data n) = true := line_ordered _ _ _

theorem constant : Support.moment true 0 (v.data n) = (v.re 0,v.im 0) := line_constant _ _ _

end Wave

end Migration.Rolling
#print axioms Migration.Rolling.Wave.jet_data
#print axioms Migration.Rolling.Wave.diff_data
#print axioms Migration.Rolling.Wave.constant

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

variable {w n k j a x : ℕ} {v : Wave} {f : ℕ → ℤ}

/-- One inequality reserves enough headroom for all signed readouts,
including the middle coefficient of a square. -/
def Room (w n : ℕ) (f : ℕ → ℤ) := (mass n f + 1)^2 < 2^(w-1)

theorem Room.small (h : Room w n f) : mass n f + 1 < 2^(w-1) := by
  have hm : 0 ≤ mass n f := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply lt_of_le_of_lt _ h
  nlinarith [sq_nonneg (mass n f)]

theorem Room.narrow (h : Room w n f) : Narrow w n f := by
  intro i hi
  have e : |f i| ≤ mass n f :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_range.mpr hi)
  exact lt_of_le_of_lt e (lt_trans (lt_add_one _) h.small)

theorem Room.square (hw : 0 < w) (h : Room w n f) : 2*(mass n f)^2 < 2^w := by
  have hm : 0 ≤ mass n f := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e : (2:ℤ)^w = (2:ℤ)^(w-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hw]
  rw [e]
  unfold Room at h
  nlinarith

def rawWave (w k x : ℕ) : Wave := ⟨extract w k x,extract w k (x >>> (k+1))⟩

def Amplitude (n : ℕ) (v : Wave) (B : ℤ) :=
  ∀ i, i ≤ n → |v.re i| ≤ B ∧ |v.im i| ≤ B

def Ready (w n k : ℕ) :=
  0 < w ∧ k+1 ≤ w ∧ (((n:ℤ)+1)*(2^k*(2*n+1:ℤ)^4)+1)^2 < 2^(w-1)

theorem raw_bound (n : ℕ) (ha : a ≤ 1) (j : ℕ) :
    Amplitude n ((rawWave w k x).order a j) (2^k*(2*(n:ℤ)+1)^j) := by
  induction j with
  | zero =>
    intro i _
    rw [Wave.order,pow_zero,mul_one]
    exact ⟨digit_bound _ _ _ _,digit_bound _ _ _ _⟩
  | succ j ih =>
    intro i hi
    have p : |2*(i:ℤ)+a| ≤ 2*n+1 := by rw [abs_of_nonneg (by positivity)]; omega
    rw [Wave.order,pow_succ,← mul_assoc]
    simp only [Wave.step,abs_neg,abs_mul]
    rw [mul_comm _ (2*n+1:ℤ)]
    exact ⟨mul_le_mul p (ih _ hi).2 (abs_nonneg _) (by positivity),
      mul_le_mul p (ih _ hi).1 (abs_nonneg _) (by positivity)⟩

theorem Ready.room (h : Ready w n k)
    (u : ∀ i, i ≤ n → |f i| ≤ 2^k*(2*(n:ℤ)+1)^4) : Room w (n+1) f := by
  have e := Finset.sum_le_card_nsmul (Finset.range (n+1)) (fun i => |f i|)
    (2^k*(2*(n:ℤ)+1)^4) fun i hi => u _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at e
  have hm : 0 ≤ mass (n+1) f := Finset.sum_nonneg (fun i _ => abs_nonneg (f i))
  exact lt_of_le_of_lt (pow_le_pow_left₀ (add_nonneg hm (by decide)) (add_le_add_left e 1) 2)
    h.2.2

def Wave.Good (v : Wave) (w n : ℕ) :=
  0 < w ∧ Room w (n+1) v.re ∧ Room w (n+1) v.im

theorem Ready.good (h : Ready w n k) (x : ℕ) (ha : a ≤ 1) (hj : j ≤ 4) :
    ((rawWave w k x).order a j).Good w n := by
  have b := raw_bound (w:=w) (k:=k) (x:=x) n ha j
  have l : (2:ℤ)^k*(2*n+1:ℤ)^j ≤ 2^k*(2*n+1:ℤ)^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) hj) (by positivity)
  exact ⟨h.1,h.room (fun i hi => (b i hi).1.trans l),h.room (fun i hi => (b i hi).2.trans l)⟩

end Migration.Rolling
#print axioms Migration.Rolling.Room.square
#print axioms Migration.Rolling.Ready.good

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

theorem large (n : ℕ) : n+1 ≤ 2^(depth n) := Nat.lt_log2_self

def Wave.pack (v : Wave) (w n : ℕ) : Packet :=
  ⟨code w (n+1) v.re,code w (n+1) v.im⟩

namespace Packet

def forward (p : Packet) (w s n : ℕ) : StatsPair :=
  let go z : Stats := ⟨s*n,charge (w*s) (n+1) z,z⟩
  (go p.x,go p.y)

def backward (p : Packet) (w s n m : ℕ) : StatsPair :=
  let go z := reflect (w*s) (n+1) (depth n) z <<< (w*(m-s*n))
  (⟨m,charge (w*s) (n+1) p.x,go p.x⟩,⟨m,charge (w*s) (n+1) p.y,-go p.y⟩)

def row (p : Packet) (w n m a : ℕ) :=
  plusPair (shiftPair w (m+a) (p.forward w 1 n)) (p.backward w 1 n m)

end Packet

variable {w n m a j k x : ℕ} {v : Wave}

theorem Wave.Good.step (h : v.Good w n) (a : ℕ) :
    (v.pack w n).step w n a = (v.step a).pack w n := by
  simp only [Packet.step,pack,Wave.step,h.2.1.narrow.times h.1 (large n),
    h.2.2.narrow.times h.1 (large n),code_neg]

theorem Ready.pack (h : Ready w n k) (x : ℕ) (ha : a ≤ 1) (hj : j ≤ 4) :
    (packet w n k x).order w n a j = ((rawWave w k x).order a j).pack w n := by
  induction j with
  | zero =>
    simp only [Packet.order,packet,read_eq h.2.1,Wave.order,Wave.pack,rawWave]
  | succ j ih =>
    rw [Packet.order,ih (by omega),Wave.order,(h.good x ha (show j ≤ 4 by omega)).step]

namespace Wave.Good

theorem total (h : v.Good w n) :
    (v.pack w n).total w n = (v.data n).mass := by
  rw [Packet.total,pack,mass_data]
  exact congrArg₂ (· + ·) (charge_eq h.1 h.2.1.narrow h.2.1.small)
    (charge_eq h.1 h.2.2.narrow h.2.2.small)

theorem zero (h : v.Good w n) :
    (v.pack w n).zero w = Time.zeroRow (v.data n) := by
  simp only [Packet.zero,pack,moment_eq h.1 h.2.1.small,zero_data]

theorem energy (h : v.Good w n) :
    (v.pack w n).energy w n = (v.data n).energy := by
  apply Int.ofNat_inj.mp
  simp only [Packet.energy,pack,h.2.1.narrow.reflect h.1 (large n),
    h.2.2.narrow.reflect h.1 (large n),Nat.cast_add,energy_eq (h.2.1.square h.1),
    energy_eq (h.2.2.square h.1),energy_data]

end Wave.Good

end Migration.Rolling
#print axioms Migration.Rolling.Ready.pack
#print axioms Migration.Rolling.Wave.Good.total
#print axioms Migration.Rolling.Wave.Good.zero
#print axioms Migration.Rolling.Wave.Good.energy

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

variable {w n s a m : ℕ} {v : Wave}

namespace Wave.Good

theorem forward (h : v.Good (w*s) n) :
    (v.pack (w*s) n).forward w s n = directPair w (line s n v.re v.im) := by
  simp only [Packet.forward,pack,direct_line,charge_eq h.1 h.2.1.narrow h.2.1.small,
    charge_eq h.1 h.2.2.narrow h.2.2.small]

theorem backward (h : v.Good (w*s) n) (hm : s*n ≤ m) :
    (v.pack (w*s) n).backward w s n m = Fast.mirror w m (line s n v.re v.im) := by
  simp only [Packet.backward,pack,mirror_line,charge_eq h.1 h.2.1.narrow h.2.1.small,
    charge_eq h.1 h.2.2.narrow h.2.2.small,h.2.1.narrow.reflect h.1 (large n),
    h.2.2.narrow.reflect h.1 (large n),reversed_eq s n w v.re hm,
    reversed_eq s n w v.im hm,Nat.add_sub_cancel]

theorem row (h : v.Good w n) (hm : n ≤ m) (a : ℕ) :
    (v.pack w n).row w n m a = Compact.row w m a (v.data n) := by
  have g : v.Good (w*1) n := by rwa [mul_one]
  have f := g.forward (w:=w) (s:=1)
  have b := g.backward (w:=w) (s:=1) (show 1*n ≤ m by simpa using hm)
  rw [mul_one] at f b
  rw [Compact.row_eq,Packet.row,Fast.row,data,line_half,f,b]

end Wave.Good

end Migration.Rolling
#print axioms Migration.Rolling.Wave.Good.forward
#print axioms Migration.Rolling.Wave.Good.backward
#print axioms Migration.Rolling.Wave.Good.row
