import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Migration.Rolling.Base

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- An integer with n base-2^w digits, starting at the least significant end.
Only the first n values of f are used. We allow arbitrary weights on the
right of identities, even when the sums would involve carries. -/
def lay (w n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range n, f i * 2^(w*i)

theorem lay_zero (w : ℕ) (f : ℕ → ℕ) : lay w 0 f = 0 := by simp [lay]

theorem lay_head (w n : ℕ) (f : ℕ → ℕ) :
    lay w (n+1) f = f 0 + 2^w * lay w n (fun i => f (i+1)) := by
  unfold lay
  rw [Finset.sum_range_succ',Finset.mul_sum,add_comm]
  simp only [mul_zero,pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_succ,pow_add]
  ring

theorem lay_ext {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, i < n → f i = g i) :
    lay w n f = lay w n g := by
  unfold lay
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem lay_add (w n : ℕ) (f g : ℕ → ℕ) :
    lay w n (fun i => f i + g i) = lay w n f + lay w n g := by
  simp [lay,add_mul,Finset.sum_add_distrib]

theorem lay_const (w n a : ℕ) (f : ℕ → ℕ) :
    lay w n (fun i => a * f i) = a * lay w n f := by
  simp only [lay,Finset.mul_sum,mul_assoc]

def twins (w : ℕ) (f : ℕ → ℕ) (i : ℕ) := f (2*i)+2^w*f (2*i+1)

theorem lay_pair (w n : ℕ) (f : ℕ → ℕ) :
    lay w (2*n) f = lay (2*w) n (twins w f) := by
  induction n with
  | zero => simp [lay]
  | succ n h =>
    rw [Nat.mul_succ,lay,Finset.sum_range_succ,Finset.sum_range_succ,← lay,h]
    unfold lay
    rw [Finset.sum_range_succ]
    unfold twins
    rw [Nat.mul_succ w (2*n),pow_add,show w*(2*n) = 2*w*n by ring]
    ring

def Good (w n : ℕ) (f : ℕ → ℕ) := ∀ i : ℕ, i < n → f i < 2^w

theorem Good.shift {w n : ℕ} {f : ℕ → ℕ} (h : Good w (n+1) f) :
    Good w n (fun i => f (i+1)) := fun i hi => h (i+1) (Nat.succ_lt_succ hi)

theorem Good.twins_lt {w n : ℕ} {f : ℕ → ℕ} (h : Good w (2*n) f) :
    Good (2*w) n (twins w f) := by
  intro i hi
  have a := h (2*i) (by omega)
  have b := h (2*i+1) (by omega)
  unfold twins
  rw [two_mul w,pow_add]
  exact (Nat.add_lt_add_right a _).trans_le (by
    rw [show 2^w + 2^w*f (2*i+1) = 2^w * (f (2*i+1)+1) by ring]
    exact Nat.mul_le_mul_left _ b)

end Migration.Rolling
#print axioms Migration.Rolling.lay_head
#print axioms Migration.Rolling.lay_pair
#print axioms Migration.Rolling.Good.twins_lt

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem mask_exact (w n : ℕ) :
    2^(w*(2*n)) = 1 + mask w n * (2^w+1) := by
  have h : ∃ d : ℕ, 2^(w*(2*n)) = 1 + d * (2^w+1) := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨d,hd⟩ := ih
      refine ⟨2^w-1 + 2^w * 2^w*d,?_⟩
      rw [Nat.mul_succ 2 n,Nat.mul_add,pow_add,hd,mul_two,pow_add]
      have m : 0 < 2^w := by positivity
      generalize 2^w = b at *
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero m.ne'
      rw [hk,Nat.succ_sub_one,Nat.succ_eq_add_one]
      ring
  obtain ⟨d,hd⟩ := h
  have e : mask w n = d := by
    simp only [mask,Nat.shiftLeft_eq,one_mul]
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    omega
  rw [e,hd]

theorem mask_step (w n : ℕ) :
    mask w (n+1) = 2^w-1 + 2^w*(0+2^w*mask w n) := by
  have e := mask_exact w (n+1)
  rw [Nat.mul_succ 2 n,Nat.mul_add,pow_add,mask_exact w n,mul_two,pow_add] at e
  have hp : 0 < 2^w := by positivity
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^w+1 by positivity)
  generalize 2^w = t at *
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hj,Nat.succ_sub_one,Nat.succ_eq_add_one]
  rw [hj,Nat.succ_eq_add_one] at e
  linarith only [e]

theorem split_bits {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) (c d : ℕ) :
    (a+2^w*c) &&& (b+2^w*d) = (a &&& b) + 2^w * (c &&& d) := by
  rw [← Nat.mod_add_div ((a+2^w*c) &&& (b+2^w*d)) (2^w)]
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,zero_add,zero_add]

theorem even_head {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) (n c : ℕ) :
    (a+2^w*(b+2^w*c)) &&& mask w (n+1) = a + 2^(2*w)*(c &&& mask w n) := by
  rw [mask_step,split_bits ha (Nat.sub_lt (by positivity) (by decide)),
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt ha,split_bits hb (by positivity),
    Nat.and_zero,two_mul w,pow_add]
  ring

theorem odd_head {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) (n c : ℕ) :
    (a+2^w*(b+2^w*c)) &&& (mask w (n+1) <<< w) =
    2^w*b + 2^(2*w)*(c &&& (mask w n <<< w)) := by
  have t : mask w (n+1) <<< w = 0+2^w*(2^w-1+2^w*(mask w n <<< w)) := by
    rw [mask_step,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    ring
  rw [t,split_bits ha (by positivity),Nat.and_zero,
    split_bits hb (Nat.sub_lt (by positivity) (by decide)),
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hb,two_mul w,pow_add]
  ring

end Migration.Rolling
#print axioms Migration.Rolling.mask_exact
#print axioms Migration.Rolling.even_head
#print axioms Migration.Rolling.odd_head

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {w n : ℕ} {f : ℕ → ℕ}

theorem Good.halves (h : Good w (2*n) f) :
    lay w (2*n) f &&& mask w n = lay (2*w) n (fun i => f (2*i)) ∧
    lay w (2*n) f &&& (mask w n <<< w) = lay (2*w) n (fun i => 2^w*f (2*i+1)) := by
  induction n generalizing f with
  | zero => simp [lay]
  | succ n ih =>
    let g (i : ℕ) := f (i+1+1)
    have hg : Good w (2*n) g := fun i hi => h (i+1+1) (by omega)
    obtain ⟨e₁,e₂⟩ := ih hg
    have a := h 0 (by omega)
    have b := h 1 (by omega)
    rw [Nat.mul_succ 2 n,lay_head,lay_head,even_head a b,odd_head a b]
    change (_ + 2^(2*w)*(lay w (2*n) g &&& mask w n) = _) ∧
      (_ + 2^(2*w)*(lay w (2*n) g &&& (mask w n <<< w)) = _)
    rw [e₁,e₂,lay_head (2*w) n,lay_head (2*w) n]
    simp only [g,Nat.mul_succ,mul_zero,zero_add,add_assoc]
    exact ⟨trivial,rfl⟩

theorem Good.twist_eq (h : Good w (2*n) f) :
    twist w n (lay w (2*n) f) = lay (2*w) n (fun i => f (2*i+1)+2^w*f (2*i)) := by
  rw [twist,h.halves.1,h.halves.2,lay_const,Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (by positivity),Nat.shiftLeft_eq,lay_add,lay_const]
  ring

theorem Good.flip_lt (h : Good w (2*n) f) :
    Good (2*w) n (fun i => f (2*i+1) + 2^w*f (2*i)) := by
  intro i hi
  have a := h (2*i+1) (by omega)
  have b := h (2*i) (by omega)
  rw [two_mul w,pow_add]
  exact (Nat.add_lt_add_right a _).trans_le (by
    rw [show 2^w + 2^w*f (2*i) = 2^w * (f (2*i)+1) by ring]
    exact Nat.mul_le_mul_left _ b)

theorem weighted_twins (w n : ℕ) (f : ℕ → ℕ) :
    lay w (2*n) (fun i => i*f i) =
      lay (2*w) n (fun i => 2^w*f (2*i+1)) +
      2 * lay (2*w) n (fun i => i*twins w f i) := by
  rw [lay_pair,← lay_const,← lay_add]
  apply lay_ext
  intro i _
  unfold twins
  ring

end Migration.Rolling
#print axioms Migration.Rolling.Good.halves
#print axioms Migration.Rolling.Good.twist_eq
#print axioms Migration.Rolling.weighted_twins

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {w d : ℕ} {f : ℕ → ℕ}

theorem stripes_eq (w d : ℕ) : stripes w d = mask w (2^d) := by
  induction d with
  | zero =>
    rw [stripes,pow_zero,show (1:ℕ)=0+1 from rfl,mask_step w 0]
    simp [mask,Nat.shiftLeft_eq]
  | succ d ih =>
    rw [stripes,ih,Nat.shiftLeft_eq]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^w+1 by positivity)
    have e := mask_exact w (2^(d+1))
    rw [show w*(2*2^(d+1)) = w*(2*2^d)+w*(2*2^d) by ring,pow_add,mask_exact w (2^d)] at e
    rw [mask_exact w (2^d)]
    linarith only [e]

theorem swap_eq (w d x : ℕ) : swap w d x = twist w (2^d) x := by rw [swap,stripes_eq,twist]

theorem Good.ramp (h : Good w (2^d) f) :
    Rolling.ramp d w (lay w (2^d) f) = lay w (2^d) (fun i => i*f i) := by
  induction d generalizing w f with
  | zero => simp [Rolling.ramp,lay]
  | succ d ih =>
    rw [pow_succ'] at h
    rw [Rolling.ramp,stripes_eq,pow_succ',h.halves.2,weighted_twins,lay_pair,ih h.twins_lt,
      Nat.shiftLeft_eq,pow_one,mul_comm _ 2]

theorem twin_reflection (n w : ℕ) (f : ℕ → ℕ) :
    lay (2*w) n (fun i => f (2*(n-1-i)+1)+2^w*f (2*(n-1-i))) =
    lay w (2*n) (fun i => f (2*n-1-i)) := by
  rw [lay_pair]
  apply lay_ext
  intro i hi
  unfold twins
  rw [show 2*(n-1-i)+1=2*n-1-2*i by omega,show 2*(n-1-i)=2*n-1-(2*i+1) by omega]

theorem Good.reverse (h : Good w (2^d) f) :
    Rolling.reverse d w (lay w (2^d) f) = lay w (2^d) (fun i => f (2^d-1-i)) := by
  induction d generalizing w f with
  | zero => simp [Rolling.reverse,lay]
  | succ d ih =>
    rw [pow_succ'] at h
    rw [Rolling.reverse,swap_eq,pow_succ',h.twist_eq,ih h.flip_lt,twin_reflection]

end Migration.Rolling
#print axioms Migration.Rolling.Good.ramp
#print axioms Migration.Rolling.Good.reverse

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {w n m d : ℕ} {f : ℕ → ℕ}

/-- All unused slots are zero. -/
def fill (n : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i < n then f i else 0

theorem Good.extend (h : Good w n f) (m : ℕ) : Good w m (Rolling.fill n f) := by
  intro i _
  unfold Rolling.fill
  split
  · exact h _ ‹_›
  · positivity

theorem lay_cut (hm : n ≤ m) (z : ∀ i, n ≤ i → i < m → f i = 0) :
    lay w m f = lay w n f := by
  symm
  apply Finset.sum_subset (Finset.range_mono hm)
  intro i hi h
  rw [z i (not_lt.mp (by simpa using h)) (Finset.mem_range.mp hi),zero_mul]

theorem lay_fill (hm : n ≤ m) (w : ℕ) (f : ℕ → ℕ) :
    lay w m (fill n f) = lay w n f := by
  rw [lay_cut (f := fill n f) hm (fun i hi _ => if_neg (not_lt.mpr hi))]
  exact lay_ext fun i h => if_pos h

theorem lay_slice (w n m : ℕ) (f : ℕ → ℕ) :
    lay w (n+m) f = lay w n f + 2^(w*n)*lay w m (fun i => f (n+i)) := by
  unfold lay
  rw [Finset.sum_range_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add,pow_add]
  ring

theorem reflect_fill (hm : n ≤ m) (w : ℕ) (f : ℕ → ℕ) :
    lay w m (fun i => fill n f (m-1-i)) =
    2^(w*(m-n))*lay w n (fun i => f (n-1-i)) := by
  conv => lhs; arg 2; rw [← Nat.sub_add_cancel hm]
  rw [lay_slice,show lay w (m-n) (fun i => fill n f (m-1-i)) = 0 by
    unfold lay
    apply Finset.sum_eq_zero
    intro i hi
    have u := Finset.mem_range.mp hi
    simp only [fill,if_neg (show ¬ m-1-i < n by omega),zero_mul],zero_add]
  congr 1
  apply lay_ext
  intro i hi
  rw [fill,if_pos (by omega),show m-1-(m-n+i)=n-1-i by omega]

theorem Good.weighted (h : Good w n f) (hd : n ≤ 2^d) :
    Rolling.ramp d w (lay w n f) = lay w n (fun i => i*f i) := by
  rw [← lay_fill hd w f,(h.extend _).ramp]
  rw [lay_cut (f := fun i => i*fill n f i) hd (fun i hi _ => by rw [fill,if_neg (not_lt.mpr hi),mul_zero])]
  exact lay_ext fun i hi => by rw [fill,if_pos hi]

theorem Good.back (h : Good w n f) (hd : n ≤ 2^d) :
    Rolling.back w n d (lay w n f) = lay w n (fun i => f (n-1-i)) := by
  rw [Rolling.back,← lay_fill hd w f,(h.extend _).reverse,reflect_fill hd,
    Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by positivity)]

end Migration.Rolling
#print axioms Migration.Rolling.lay_fill
#print axioms Migration.Rolling.Good.weighted
#print axioms Migration.Rolling.Good.back

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of signed digits at the power-of-two base. -/
def code (w n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ Finset.range n, f i * 2^(w*i)

def Narrow (w n : ℕ) (f : ℕ → ℤ) :=
  ∀ i : ℕ, i < n → |f i| < 2^(w-1)

variable {w n d : ℕ} {f g : ℕ → ℤ}

theorem code_nat (w n : ℕ) (a : ℕ → ℕ) :
    (lay w n a : ℤ) = code w n (fun i => (a i:ℤ)) := by
  simp only [lay,code,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem code_ext (h : ∀ i, i < n → f i = g i) :
    code w n f = code w n g := by
  unfold code
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem code_add (w n : ℕ) (f g : ℕ → ℤ) :
    code w n (fun i => f i + g i) = code w n f + code w n g := by
  simp [code,add_mul,Finset.sum_add_distrib]

theorem code_neg (w n : ℕ) (f : ℕ → ℤ) :
    code w n (fun i => -f i) = -code w n f := by simp [code,Finset.sum_neg_distrib]

theorem code_scale (w n : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    code w n (fun i => a*f i) = a * code w n f := by
  simp only [code,Finset.mul_sum,mul_assoc]

theorem code_slice (w n m : ℕ) (f : ℕ → ℤ) :
    code w (n+m) f = code w n f + 2^(w*n)*code w m (fun i => f (n+i)) := by
  unfold code
  rw [Finset.sum_range_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add,pow_add]
  ring

theorem tiles (hw : 0 < w) (n : ℕ) (a : ℕ) :
    tile w n * a = lay w n (fun _ => a) := by
  have t : 1 < 2^w := one_lt_pow₀ (by decide) hw.ne'
  have e : 2^(w*n) = 1 + lay w n (fun _ => 1) * (2^w-1) := by
    induction n with
    | zero => simp [lay]
    | succ n ih =>
      rw [lay_head,Nat.mul_succ,pow_add,ih]
      generalize 2^w = k at *
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hj,Nat.succ_sub_one,Nat.succ_eq_add_one]
      ring
  have l : tile w n = lay w n (fun _ => 1) := by
    simp only [tile,Nat.shiftLeft_eq,one_mul]
    exact Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt t) (by omega)
  rw [l,mul_comm,← lay_const]
  simp only [mul_one]

theorem offset_eq (hw : 0 < w) (n : ℕ) :
    offset w n = lay w n (fun _ => 2^(w-1)) := by
  rw [offset,Nat.shiftLeft_eq,tiles hw]

def raise (w : ℕ) (f : ℕ → ℤ) (i : ℕ) := (f i + 2^(w-1)).toNat

theorem Narrow.raise (h : Narrow w n f) (hw : 0 < w) :
    Good w n (Rolling.raise w f) ∧
    ∀ i, i < n → (Rolling.raise w f i:ℤ) = f i + 2^(w-1) := by
  have hh : (2:ℤ)^w = 2^(w-1)+(2:ℤ)^(w-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hw,pow_succ]
    ring
  have e (i : ℕ) (hi : i < n) := abs_lt.mp (h i hi)
  constructor
  · intro i hi
    apply Int.ofNat_lt.mp
    push_cast
    rw [Rolling.raise,Int.toNat_of_nonneg (by linarith only [e i hi])]
    linarith only [e i hi,hh]
  · intro i hi
    exact Int.toNat_of_nonneg (by linarith only [e i hi])

theorem Narrow.lay_eq (h : Narrow w n f) (hw : 0 < w) :
    (code w n f + offset w n).toNat = lay w n (Rolling.raise w f) := by
  have e : code w n f + offset w n = (lay w n (Rolling.raise w f):ℤ) := by
    rw [offset_eq hw,code_nat,code_nat,← code_add]
    exact code_ext fun i hi => by simp only [(h.raise hw).2 i hi];push_cast;rfl
  rw [e,Int.toNat_natCast]

end Migration.Rolling
#print axioms Migration.Rolling.code_slice
#print axioms Migration.Rolling.tiles
#print axioms Migration.Rolling.Narrow.lay_eq

namespace Migration.Rolling
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {w n d : ℕ} {f : ℕ → ℤ}

theorem offset_good (hw : 0 < w) (n : ℕ) : Good w n (fun _ => 2^(w-1)) := by
  intro _ _
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem Narrow.weight (h : Narrow w n f) (hw : 0 < w) (hd : n ≤ 2^d) :
    Rolling.weight w n d (code w n f) = code w n (fun i => (i:ℤ)*f i) := by
  rw [Rolling.weight,h.lay_eq hw,(h.raise hw).1.weighted hd,
    offset_eq hw,(offset_good hw n).weighted hd,code_nat,code_nat]
  rw [sub_eq_iff_eq_add,← code_add]
  apply code_ext
  intro i hi
  push_cast
  rw [(h.raise hw).2 i hi]
  ring

theorem Narrow.reflect (h : Narrow w n f) (hw : 0 < w) (hd : n ≤ 2^d) :
    Rolling.reflect w n d (code w n f) = code w n (fun i => f (n-1-i)) := by
  rw [Rolling.reflect,h.lay_eq hw,(h.raise hw).1.back hd,
    offset_eq hw,code_nat,code_nat,sub_eq_iff_eq_add,← code_add]
  apply code_ext
  intro i hi
  push_cast
  exact (h.raise hw).2 _ (by omega)

theorem Narrow.times (h : Narrow w n f) (hw : 0 < w) (hd : n ≤ 2^d) (a : ℕ) :
    Rolling.times w n d a (code w n f) = code w n (fun i => (2*(i:ℤ)+a)*f i) := by
  rw [Rolling.times,h.weight hw hd,← code_scale,← code_scale,← code_add]
  apply code_ext
  intro i _
  ring

end Migration.Rolling
#print axioms Migration.Rolling.Narrow.weight
#print axioms Migration.Rolling.Narrow.reflect
#print axioms Migration.Rolling.Narrow.times
