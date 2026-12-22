import Migration.Carrier.TraceSpace.JointContraction

/-! # Time estimates for a Fourier term with a freely chosen upper frequency -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Frequency LongPeriod Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}

/-- A path assigned scale w. Its two fourth-order bounds are charged to
the same cost as its zeroth-order uniform norm. -/
structure Packet (R w : ℝ) (x : Paths a b) (A : ℝ) : Prop where
  cap : ‖x‖ ≤ A
  mass : w^4 * ‖incl a b x‖ ≤ A
  high : w^4 * ‖x‖ ≤ R*A

theorem incl_mul (x y : Paths a b) :
    ‖incl a b (x*y)‖ ≤ ‖x‖ * ‖incl a b y‖ := by
  have h := (massTimes a b).bound x ((massScale a b).out y)
  rw [(massTimes a b).out] at h
  exact h

namespace Packet
variable (p : Packet R w x A)
include p

theorem nn : 0 ≤ A := (norm_nonneg _).trans p.cap

theorem grow (r : 0 ≤ R) (h : A ≤ B) : Packet R w x B :=
  ⟨p.cap.trans h,p.mass.trans h,p.high.trans (mul_le_mul_of_nonneg_left h r)⟩

theorem smul (c : ℂ) : Packet R w (c • x) (‖c‖*A) := by
  constructor
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left p.cap (norm_nonneg _)
  · rw [map_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left p.mass (norm_nonneg _)
  rw [norm_smul,mul_left_comm,mul_left_comm R]
  exact mul_le_mul_of_nonneg_left p.high (norm_nonneg _)

theorem absorb (k : ‖y‖ ≤ B) : Packet R w (x*y) (A*B) := by
  have d := (norm_nonneg _).trans k
  have t := mul_le_mul_of_nonneg_right p.mass d
  have v := mul_le_mul_of_nonneg_right p.high d
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul p.cap k (norm_nonneg _) p.nn)
  · rw [mul_comm x]
    apply le_trans (mul_le_mul_of_nonneg_left
      ((incl_mul y x).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))) (by positivity))
    rw [mul_comm B,← mul_assoc]
    exact t
  apply le_trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le x y).trans (mul_le_mul_of_nonneg_left k (norm_nonneg _))) (by positivity))
  rw [← mul_assoc,← mul_assoc]
  exact v
end Packet

end

/-! ## The factor with the larger scale supplies the entire integral gain -/

section
open Evolution Frequency LongPeriod Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}

namespace Packet

theorem expand (p : Packet R w x A) (hz : 1 ≤ z) :
    Packet R (w*z) x (z^4*A) := by
  constructor
  · exact p.cap.trans (le_mul_of_one_le_left p.nn (one_le_pow₀ hz))
  · rw [mul_pow,mul_comm (w^4),mul_assoc]
    exact mul_le_mul_of_nonneg_left p.mass (by positivity)
  rw [mul_pow,mul_comm (w^4),mul_assoc,mul_left_comm R]
  exact mul_le_mul_of_nonneg_left p.high (by positivity)

theorem product (p : Packet R w x A) (q : Packet R z y B) :
    Packet R (max w z*2) (x*y) (16*(A*B)) := by
  rw [show (16:ℝ) = 2^4 by norm_num]
  rcases le_total z w with h|h
  · rw [max_eq_left h]
    exact (p.absorb q.cap).expand (by norm_num)
  rw [max_eq_right h,mul_comm x,mul_comm A]
  exact (q.absorb p.cap).expand (by norm_num)

end Packet

structure Atom (N : ℤ) (L R : ℝ) (i : ℕ) (m : ℤ) (w : ℝ) (x : Paths a b) (A : ℝ) : Prop where
  scale : L ≤ w
  frequency : LongPeriod.weight N m ≤ w
  cost : 0 ≤ A
  control : Packet R w x (w^i*A)

namespace Atom
variable (p : Atom N L R i m w x A)
include p

theorem one : 1 ≤ w := (weight_one N m).trans p.frequency
theorem pos : 0 < w := zero_lt_one.trans_le p.one

theorem product (r : 0 ≤ R) (q : Atom N L R j n z y B) :
    Atom N L R (i+j) (m+n) (max w z*2) (x*y) (16*(A*B)) := by
  have e : w ≤ max w z*2 := (le_max_left w z).trans (by linarith [p.pos,le_max_left w z])
  have d : z ≤ max w z*2 := (le_max_right w z).trans (by linarith [q.pos,le_max_right w z])
  have u := p.cost
  have t := q.cost
  refine ⟨p.scale.trans e,?_,by positivity,(p.control.product q.control).grow r ?_⟩
  · have l := p.frequency
    have k := q.frequency
    unfold LongPeriod.weight at *
    rw [waveNo_add]
    linarith [abs_add_le (waveNo N m) (waveNo N n),le_max_left w z,le_max_right w z]
  have s := p.pos
  have h := q.pos
  rw [pow_add]
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.le e i) u
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le d j) t
  exact (mul_le_mul_of_nonneg_left (mul_le_mul a b (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 16)).trans (le_of_eq (by ring))
end Atom

end

/-! ## Smooth factors, conjugation and the gain on lower-order terms -/

section
open Evolution Frequency LongPeriod Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}

namespace Atom
variable (p : Atom N L R i m w x A)
include p

theorem smooth (r : 0 ≤ R) (n : ℤ) (y : Paths a b) :
    Atom N L R i (m+n) (w*LongPeriod.weight N n) (x*y)
      (A*(LongPeriod.weight N n^4*‖y‖)) := by
  let z := LongPeriod.weight N n
  have v : 1 ≤ z := weight_one N n
  have d : w ≤ w*z := le_mul_of_one_le_right p.pos.le v
  have e := p.cost
  have t := p.pos
  refine ⟨p.scale.trans d,(weight_add N m n).trans (mul_le_mul_of_nonneg_right
    p.frequency (zero_le_one.trans v)),mul_nonneg e (by positivity),
    ((p.control.absorb (le_refl ‖y‖)).expand v).grow r ?_⟩
  change z^4 * (w^i*A*‖y‖) ≤ (w*z)^i * (A*(z^4*‖y‖))
  exact (le_of_eq (by ring : z^4 * (w^i*A*‖y‖) = w^i*(A*(z^4*‖y‖)))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.le d _) (by positivity))

theorem conjugate : Atom N L R i (-m) w (star x) A := by
  have v := p.control
  refine ⟨p.scale,?_,p.cost,?_⟩
  · simpa [LongPeriod.weight,waveNo,neg_div] using p.frequency
  exact ⟨by rw [norm_star x]; exact v.cap,by rw [incl_star]; exact v.mass,
    by rw [norm_star x]; exact v.high⟩

theorem smul (c : ℂ) : Atom N L R i m w (c • x) (‖c‖*A) := by
  refine ⟨p.scale,p.frequency,mul_nonneg (norm_nonneg _) p.cost,?_⟩
  rw [mul_left_comm]
  exact p.control.smul c

theorem raise (r : 0 ≤ R) (l : 0 < L) :
    Atom N L R (i+1) m w x (L⁻¹*A) := by
  have e := p.cost
  have t := p.pos
  refine ⟨p.scale,p.frequency,by positivity,p.control.grow r ?_⟩
  rw [pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left e (by rw [← div_eq_mul_inv,one_le_div l]; exact p.scale)
end Atom

end

/-! ## Closing the critical estimate with one spatial weight left over -/

section
open Evolution Frequency LongPeriod Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}

namespace Atom
variable (p : Atom N L R i m w x A)
include p

theorem trace (h : i = 0) : ‖x‖ ≤ A := by simpa [h] using p.control.cap

theorem weighted (u : i ≤ 3) :
    LongPeriod.weight N m * ‖x‖ ≤ R*A ∧ LongPeriod.weight N m * ‖incl a b x‖ ≤ A := by
  have s := p.pos
  have d (y : ℝ) (v : 0 ≤ y) :
      w^i * (LongPeriod.weight N m*y) ≤ w^4*y := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left p.frequency
      (pow_nonneg s.le i)).trans ((pow_succ w i).symm.trans_le
        (pow_le_pow_right₀ p.one (by omega)))) v
  have t := p.control.high
  rw [mul_left_comm] at t
  exact ⟨le_of_mul_le_mul_left ((d _ (norm_nonneg _)).trans t) (pow_pos s _),
    le_of_mul_le_mul_left ((d _ (norm_nonneg _)).trans p.control.mass) (pow_pos s _)⟩
end Atom

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.incl_mul
#print axioms MigrationGeometry.Carrier.TraceSpace.Packet.absorb
#print axioms MigrationGeometry.Carrier.TraceSpace.Atom.product
#print axioms MigrationGeometry.Carrier.TraceSpace.Atom.smooth
#print axioms MigrationGeometry.Carrier.TraceSpace.Atom.raise
#print axioms MigrationGeometry.Carrier.TraceSpace.Atom.weighted
