import SolitonClassification.Limits.MomentLaws

/-! # One periodic antiderivative gains the inverse fast frequency -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Laws
variable {d : Frame} {r b : ℝ} (s : Laws d r b)

def fastCost := 1024*inverseCost

theorem fastCost_pos : 0<fastCost := mul_pos (by norm_num) inverseCost_pos

private theorem transport {n i j k : ℕ} {D : ℝ} {P : Frame.Parts} {T : Reading}
    (p : d.Controlled P) (a : i≤1) (l : i+j+k≤6*n+6)
    (u : 0≤D) (m : d.Dom T (6*n+6+2) D) (f : Wave) :
    |T (d.act P (n+1) i j k (invert f) (variation f))|
    ≤ fastCost*(n+1:ℝ)*D*‖f‖ := by
  have h := d.act_bound (n:=n+1) p u m a l (by omega) (invert f) (variation f)
  apply h.trans
  have z : 512*((↑(n+1:ℕ):ℝ)+1)≤1024*(n+1:ℝ) := by
    push_cast;linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right z u) (variation_bound f)
    (by positivity) (by positivity)).trans
  rw [fastCost];exact le_of_eq (by ring)

theorem oscillation {n : ℕ} {M V : ℝ} (p : 0≤M) (v : 0≤V)
    (h : s.Raw (n+1) M) (q : s.Tilt (n+1) V) :
    s.Osc n (fastCost*(n+1:ℝ)*(M+V)/r) := by
  intro i j k a l f
  have z := add_le_add
    (transport d.controlled_drift a l p (Frame.Dom.weaken h (by omega) le_rfl) f)
    (transport d.controlled_spin a l v (Frame.Dom.weaken q (by omega) le_rfl) f)
  have e := s.fast n i j k f
  rw [add_assoc] at e
  rw [div_mul_eq_mul_div,le_div_iff₀ s.rp,mul_comm _ r,←show ∀ t : ℝ, |r*t|=r* |t| from fun t => by rw [abs_mul,abs_of_pos s.rp],
    eq_neg_of_add_eq_zero_left e,abs_neg]
  exact (abs_add_le _ _).trans (z.trans (le_of_eq (by ring)))

theorem first_bound {V : ℝ} (v : 0≤V) (q : s.Tilt 1 V) :
    |center (s.B 0) U| ≤ fastCost*V/r := by
  have z := transport (n:=0) (i:=0) (j:=0) (k:=0) d.controlled_drift
    (by decide) (by decide) v (Frame.Dom.weaken q (by decide) le_rfl) (mW^2)
  rw [le_div_iff₀ s.rp,mul_comm _ r,←show ∀ t : ℝ, |r*t|=r* |t| from fun t => by rw [abs_mul,abs_of_pos s.rp],
    eq_neg_of_add_eq_zero_left s.first,abs_neg]
  simp only [Nat.cast_zero,zero_add,mul_one] at z
  exact z.trans (mul_le_of_le_one_right (mul_nonneg fastCost_pos.le v) small_u)

end Laws

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Laws.oscillation
#print axioms ClosedSimilarity.Limits.Exponential.Laws.first_bound
