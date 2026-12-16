import CentroidEscape.ShortDigits

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- Split at the midpoint of the radix interval. -/
def next (z : ℤ) := (z+base/2)/base

/-- Unpacking can stop at any depth. Undecoded high coefficients are
    charged at the absolute value of the residual integer. -/
def load : ℕ → ℤ → ℕ
  | 0,z => z.natAbs
  | n+1,z => let a := next z; (z-base*a).natAbs + load n a

theorem next_push {c : ℤ} (hc : 2*c.natAbs < base.natAbs) (a : ℤ) :
    next (c+base*a) = a := by
  have hv : 0 < base := by decide +kernel
  have e : (base.natAbs:ℤ) = base := by rw [Int.natCast_natAbs,abs_of_pos hv]
  have u : 0 ≤ c+base/2 := by omega
  have v : c+base/2 < base := by omega
  unfold next
  rw [show c+base*a+base/2=c+base/2+base*a by ring,
    Int.add_mul_ediv_left _ _ hv.ne',Int.ediv_eq_zero_of_lt u v,zero_add]

theorem load_zero (n : ℕ) : load n 0 = 0 := by
  have h : next 0 = 0 := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih => simp [load,h,ih]

theorem leading {c : ℤ} (hc : 2*c.natAbs < base.natAbs) (a : ℤ) :
    c.natAbs+a.natAbs ≤ (c+base*a).natAbs := by
  by_cases h : a = 0
  · subst a; simp
  have u := Int.natAbs_add_le (c+base*a) (-c)
  rw [show c+base*a+-c=base*a by ring,Int.natAbs_neg,Int.natAbs_mul] at u
  have s := Nat.mul_le_mul_right a.natAbs hc
  have t := Nat.mul_le_mul_left (2*c.natAbs) (Int.natAbs_pos.mpr h)
  rw [Nat.succ_mul] at s
  omega

theorem Digits.control {x : ℝ} {a : ℤ} {b : ℝ} {m : ℕ}
    (e : Digits x a b m) (h : 2*m < base.natAbs) (u : |x| ≤ 1) (n : ℕ) :
    |b| ≤ (load n a:ℝ) := by
  induction e generalizing n with
  | empty => simp [load_zero]
  | @push a b m k c _ s ih =>
    have hc : 2*c.natAbs < base.natAbs := by omega
    have hh : 2*m < base.natAbs := by omega
    have g (j : ℕ) : |(c:ℝ)+x*b| ≤ (↑(c.natAbs+load j a):ℝ) := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,Nat.cast_add]
      have p : (c.natAbs:ℝ) = |(c:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      rw [p]
      exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) u).trans (ih hh j))
    cases n with
    | zero => exact (g 0).trans (Nat.cast_le.mpr (leading hc a))
    | succ n =>
      simp only [load,next_push hc,add_sub_cancel_right]
      exact g n

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Digits.control
