import LengthGrowth.Winding.Angles
import LengthGrowth.Winding.Slope

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
variable {a : Profile}

theorem primitive_compare {f g F G : ℝ → ℝ} {x y : ℝ} (h : x ≤ y)
    (df : ∀ t, HasDerivAt f (F t) t) (dg : ∀ t, HasDerivAt g (G t) t)
    (he : ∀ t ∈ Icc x y, |F t| ≤ G t) : |f y - f x| ≤ g y - g x := by
  have lo := increasing h (f := fun t => g t + f t) (d := fun t => G t + F t)
    (fun s _ => (dg s).add (df s)) (fun s hs => by linarith only [abs_le.mp (he s hs)])
  have hi := increasing h (f := fun t => g t - f t) (d := fun t => G t - F t)
    (fun s _ => (dg s).sub (df s)) (fun s hs => by linarith only [abs_le.mp (he s hs)])
  rw [abs_le]
  constructor <;> linarith only [lo,hi]

theorem linear_k (ha : Matching.Front a) {s : ℝ} (hs : s ∈ Icc (0:ℝ) (5/4)) :
    |a.k s| ≤ 51/20*s := by
  have h (x : ℝ) : HasDerivAt (fun t => 12/5*t + (3/32)*t^3) (envelope x) x := by
    apply (((hasDerivAt_id' x).const_mul (12/5)).add
      (((hasDerivAt_id' x).pow 3).const_mul (3/32))).congr_deriv
    unfold envelope
    ring
  have b := primitive_compare hs.1 a.dk h (fun t ht => slope_bound ha ht.1)
  rw [ha.origin.1,sub_zero] at b
  have m : s^2 ≤ (5/4:ℝ)^2 := pow_le_pow_left₀ hs.1 hs.2 2
  linarith only [b,hs.1,mul_le_mul_of_nonneg_left m hs.1]

def turn (a : Profile) (s : ℝ) := ∫ t in (0:ℝ)..s, a.k t

theorem turn_deriv (a : Profile) (s : ℝ) :
    HasDerivAt (turn a) (a.k s) s := by
  have h := continuous_iff_continuousAt.mpr fun t => (a.dk t).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem initial_turn (ha : Matching.Front a) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) (5/4)) (hy : y ∈ Icc (0:ℝ) (5/4)) :
    |turn a x - turn a y| ≤ |51/40*(x^2 - y^2)| := by
  have h (t : ℝ) : HasDerivAt (fun s => 51/40*s^2) (51/20*t) t := by
    apply (((hasDerivAt_id' t).pow 2).const_mul (51/40)).congr_deriv
    ring
  rcases le_total y x with he|he
  · apply (primitive_compare he (turn_deriv a) h (fun t ht =>
      linear_k ha (Icc_subset_Icc hy.1 hx.2 ht))).trans
    rw [← mul_sub]
    exact le_abs_self _
  · rw [abs_sub_comm,← abs_neg (51/40*(x^2-y^2)),← mul_neg,neg_sub]
    apply (primitive_compare he (turn_deriv a) h (fun t ht =>
      linear_k ha (Icc_subset_Icc hx.1 hy.2 ht))).trans
    rw [← mul_sub]
    exact le_abs_self _

theorem direction_change (ha : Matching.Front a) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) (5/4)) (hy : y ∈ Icc (0:ℝ) (5/4)) :
    ‖a.direction x - a.direction y‖^2 ≤ (51/40*(x^2 - y^2))^2 := by
  have h := (spin_lip _ _).trans (initial_turn ha hx hy)
  simpa only [sq_abs,Profile.direction,spin,turn] using pow_le_pow_left₀ (norm_nonneg _) h 2

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.linear_k
#print axioms LengthGrowth.Winding.initial_turn
#print axioms LengthGrowth.Winding.direction_change
