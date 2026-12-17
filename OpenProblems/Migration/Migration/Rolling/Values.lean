import Migration.Rolling.Base
import Migration.Rolling.Arrays
import Migration.CompactTestMask
import Migration.SpectralCapSum

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n k w : ℕ}

theorem unsigned_eq (w k x i : ℕ) :
    unsigned w k x i = (x / 2^(w*i)) % 2^(k+1) := by
  rw [unsigned,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod]

theorem digit_bound (w k x i : ℕ) : |extract w k x i| ≤ (2:ℤ)^k := by
  have h := Nat.mod_lt (x/2^(w*i)) (show 0 < 2^(k+1) by positivity)
  have g : (↑((x / 2^(w*i)) % 2^(k+1)) : ℤ) < 2^k*2 :=
    (Int.ofNat_lt.mpr h).trans_eq (by push_cast; exact pow_succ (2:ℤ) k)
  rw [extract,unsigned_eq,abs_le]
  omega

theorem mask_read (ht : k+1 ≤ w) (n x : ℕ) :
    x &&& (tile w n * (2^(k+1)-1)) = lay w n (unsigned w k x) := by
  rw [tiles (show 0 < w by omega)]
  have r : 2^(k+1) ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) ht
  have b : (2:ℕ)^(k+1)-1 < 2^w := Nat.sub_lt (by positivity) (by decide) |>.trans_le r
  induction n generalizing x with
  | zero => simp [lay]
  | succ n ih =>
    rw [lay_head,lay_head]
    conv => lhs;arg 1;rw [← Nat.mod_add_div x (2^w)]
    rw [split_bits (Nat.mod_lt _ (by positivity)) b,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow (2:ℕ) ht),ih,unsigned_eq,mul_zero,pow_zero,Nat.div_one]
    congr 2
    apply lay_ext
    intro i _
    rw [unsigned_eq,unsigned_eq,Nat.div_div_eq_div_mul,← pow_add,Nat.mul_succ,add_comm w]

theorem read_eq (ht : k+1 ≤ w) (n x : ℕ) :
    read w n k x = code w n (extract w k x) := by
  have e : (tile w n <<< (k+1)) - tile w n = tile w n * (2^(k+1)-1) := by
    rw [Nat.shiftLeft_eq,Nat.mul_sub,mul_one]
  unfold read
  dsimp only
  rw [e,mask_read ht,Nat.shiftLeft_eq,tiles (show 0 < w by omega),
    code_nat,code_nat,sub_eq_add_neg,← code_neg,← code_add]
  apply code_ext
  intro i _
  simp [extract,sub_eq_add_neg]

end Migration.Rolling
#print axioms Migration.Rolling.digit_bound
#print axioms Migration.Rolling.read_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- The coefficient at place P in a product, recovered up to higher
places in base B. The allowed contribution of lower places is P*m/B. -/
def Window (P B x y m : ℤ) : Prop :=
  ∃ a r : ℤ, x = P*(y+B*a)+r ∧ |r| *B ≤ P*m

namespace Window
variable {P B x y m x' y' m' : ℤ}

theorem zero (P B : ℤ) : Window P B 0 0 0 := by
  exact ⟨0,0,by simp⟩

theorem add (h : Window P B x y m) (h' : Window P B x' y' m') (b : 0 ≤ B) :
    Window P B (x+x') (y+y') (m+m') := by
  obtain ⟨a,r,h₁,h₂⟩ := h
  obtain ⟨a',r',h₃,h₄⟩ := h'
  refine ⟨a+a',r+r',by rw [h₁,h₃]; ring,?_⟩
  apply (mul_le_mul_of_nonneg_right (abs_add_le r r') b).trans
  rw [add_mul,mul_add]
  exact add_le_add h₂ h₄

theorem sum (b : 0 ≤ B) {n : ℕ} {f g t : ℕ → ℤ}
    (h : ∀ i, i < n → Window P B (f i) (g i) (t i)) :
    Window P B (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, g i)
      (∑ i ∈ Finset.range n, t i) := by
  induction n with
  | zero => simpa using zero P B
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    exact add (ih (fun i hi => h _ (by omega))) (h _ (by omega)) b

theorem read (h : Window P B x y m) (hp : 0 < P) (hb : 0 < B) (hm : 2*m < B)
    (hy : 0 ≤ y) (h₁ : y < B) :
    recover P B x = y := by
  obtain ⟨a,r,e,b⟩ := h
  have hr : 2*|r| < P := by
    apply lt_of_mul_lt_mul_right _ hb.le
    linarith only [b,mul_lt_mul_of_pos_left hm hp]
  have h₂ : (2*r+P) / (2*P) = 0 :=
    Int.ediv_eq_zero_of_lt (by linarith only [hr,neg_le_abs r]) (by
      linarith only [hr,le_abs_self r])
  rw [recover,e,show 2*(P*(y+B*a)+r)+P=2*P*(y+B*a)+(2*r+P) by ring,
    Int.mul_add_ediv_left _ _ (by positivity),h₂,add_zero,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hy h₁]

theorem term {n i j : ℕ} (hb : 1 ≤ B) (hi : i < n) (hj : j < n) (a b : ℤ) :
    Window (B^(n-1)) B ((a*B^i)*(b*B^(n-1-j)))
      (if i=j then a*b else 0) (|a| *|b|) := by
  have hB : 0 < B := by omega
  rw [show (a*B^i)*(b*B^(n-1-j))=B^(i+(n-1-j))*(a*b) by rw [pow_add];ring]
  rcases lt_trichotomy i j with h|h|h
  · refine ⟨0,B^(i+(n-1-j))*(a*b),by rw [if_neg h.ne]; ring,?_⟩
    rw [abs_mul,abs_of_pos (by positivity : 0 < B^(i+(n-1-j))),abs_mul,
      mul_right_comm,← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by omega)) (by positivity)
  · exact ⟨0,0,by rw [if_pos h,show i+(n-1-j)=n-1 by omega]; ring,
      by rw [abs_zero,zero_mul];positivity⟩
  · refine ⟨B^(i-j-1)*(a*b),0,?_,by rw [abs_zero,zero_mul];positivity⟩
    rw [if_neg h.ne',show i+(n-1-j)=n-1+(i-j-1+1) by omega,pow_add,pow_succ]
    ring

end Window

end Migration.Rolling
#print axioms Migration.Rolling.Window.read
#print axioms Migration.Rolling.Window.term

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n w : ℕ} {f g : ℕ → ℤ}

def mass (n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ Finset.range n, |f i|

def dot (n : ℕ) (f g : ℕ → ℤ) := ∑ i ∈ Finset.range n, f i * g i

theorem code_base (w n : ℕ) (f : ℕ → ℤ) :
    code w n f = ∑ i ∈ Finset.range n, f i * ((2:ℤ)^w)^i := by
  simp only [code,pow_mul]

theorem code_reversed (w n : ℕ) (f : ℕ → ℤ) :
    code w n (fun i => f (n-1-i)) =
      ∑ i ∈ Finset.range n, f i * ((2:ℤ)^w)^(n-1-i) := by
  rw [code_base,← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [show n-1-(n-1-i)=i by omega]

/-- A single coefficient of a convolution suffices for any dot product. -/
theorem central (w n : ℕ) (f g : ℕ → ℤ) :
    Window (((2:ℤ)^w)^(n-1)) (2^w)
      (code w n f * code w n (fun i => g (n-1-i))) (dot n f g)
      (mass n f * mass n g) := by
  have h : dot n f g = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i=j then f i*g j else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq,if_pos hi]
  rw [code_base,code_reversed,Finset.sum_mul_sum,h,mass,mass,Finset.sum_mul_sum]
  apply Window.sum (by positivity)
  intro i hi
  apply Window.sum (by positivity)
  intro j hj
  exact Window.term (one_le_pow₀ (by decide)) hi hj _ _

theorem dot_bound (n : ℕ) (f g : ℕ → ℤ) : |dot n f g| ≤ mass n f * mass n g := by
  rw [dot,mass,mass,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => abs_nonneg (g j)) hi)
    (abs_nonneg _)

theorem energy_eq (h : 2*(mass n f)^2 < 2^w) :
    (energy w n (code w n f) (code w n (fun i => f (n-1-i))) : ℤ) = dot n f f := by
  have hp : 0 ≤ dot n f f :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (f i))
  have hu := dot_bound n f f
  rw [abs_of_nonneg hp,← sq] at hu
  rw [energy,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul]
  push_cast
  rw [pow_mul,(central w n f f).read (by positivity) (by positivity)
    (by rwa [← sq]) hp (by omega),Int.toNat_of_nonneg hp]

end Migration.Rolling
#print axioms Migration.Rolling.central
#print axioms Migration.Rolling.dot_bound
#print axioms Migration.Rolling.energy_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n w : ℕ} {f : ℕ → ℤ}

theorem code_sum (w n : ℕ) (f : ℕ → ℤ) :
    ∃ q : ℤ, code w n f = (∑ i ∈ Finset.range n, f i) + (2^w-1)*q := by
  have h (i : ℕ) : ∃ q : ℤ, (2:ℤ)^(w*i) = 1 + (2^w-1)*q := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨q,e⟩ := ih
      exact ⟨1+2^w*q,by rw [Nat.mul_succ,pow_add,e]; ring⟩
  induction n with
  | zero => exact ⟨0,by simp [code]⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := h n
    refine ⟨q+f n*r,?_⟩
    rw [code,Finset.sum_range_succ,← code,hq,hr,Finset.sum_range_succ (f:=f)]
    ring

theorem moment_eq (hw : 0 < w) (h : mass n f + 1 < 2^(w-1)) :
    moment w (code w n f) = ∑ i ∈ Finset.range n, f i := by
  have e : (2:ℤ)^w = 2*(2:ℤ)^(w-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hw,pow_succ]
    ring
  have hu : |∑ i ∈ Finset.range n, f i| ≤ mass n f := Finset.abs_sum_le_sum_abs _ _
  rw [abs_le] at hu
  obtain ⟨q,hq⟩ := code_sum w n f
  rw [e] at hq
  unfold moment
  dsimp only
  rw [Nat.shiftLeft_eq,one_mul]
  push_cast
  rw [hq,add_right_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega)
    (by omega),add_sub_cancel_right]

end Migration.Rolling
#print axioms Migration.Rolling.code_sum
#print axioms Migration.Rolling.moment_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest
open ExactInitial.Packed SpectralCap Bigraded

variable {n w : ℕ} {f : ℕ → ℤ}

def cost (n : ℕ) (f : ℕ → ℤ) : ℕ := ∑ i ∈ Finset.range n, (f i).natAbs

theorem mass_eq (n : ℕ) (f : ℕ → ℤ) : (cost n f:ℤ) = mass n f := by
  simp only [cost,mass,Nat.cast_sum,Int.natCast_natAbs]

theorem as_digits (w r : ℕ) (x : ℤ) : positive w r x = Compact.digits w r x := rfl

theorem tile_eq (w n : ℕ) : tile (w+1) n = Lane.repeatOne w n := by
  have h (n) : tile (w+1) n = lay (w+1) n (fun _ => 1) := by
    simpa only [mul_one] using tiles (Nat.succ_pos w) n 1
  rw [h]
  induction n with
  | zero => simp [lay]
  | succ n ih => rw [lay_head,Lane.repeat_succ,ih,Lane.radix]

theorem charge_math (w n : ℕ) (x : ℤ) :
    charge (w+1) n x = Lane.absSum w n x := by
  rw [charge,Nat.add_sub_cancel,tile_eq,← Compact.mask_eq,as_digits,as_digits,Compact.digits_eq,
    Compact.digits_eq,Lane.absSum]

theorem charge_eq (hw : 0 < w) (h : Narrow w n f) (u : mass n f + 1 < 2^(w-1)) :
    charge w n (code w n f) = cost n f := by
  obtain _|w := w
  · omega
  have e : ((Lane.radix w:ℕ):ℤ) = 2^(w+1) := by simp [Lane.radix]
  have hc (i : ℕ) (hi : i < n) : (f i).natAbs < 2^w := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat]
    exact h i hi
  rw [charge_math,code_base,← e]
  apply Lane.abs_sum hc
  change cost n f < 2^(w+1)-1
  have : (cost n f:ℤ) + 1 < 2^w := by rw [mass_eq]; exact u
  have k : cost n f + 1 < 2^w := by exact_mod_cast this
  rw [pow_succ]
  omega

end Migration.Rolling
#print axioms Migration.Rolling.tile_eq
#print axioms Migration.Rolling.charge_math
#print axioms Migration.Rolling.charge_eq
