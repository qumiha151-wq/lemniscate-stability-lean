import SolitonClassification.Limits.FastEstimate

/-! # A logarithmic test determines the otherwise missing first moment -/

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

theorem resonant {D : ℝ} (p : 0≤D) (h : s.Osc 1 D) :
    |s.T 1 (d.atom 1 0 0 1)| ≤ 9*D := by
  have v := d.cost_W (center (s.T 1)) 0 D p (Frame.Dom.weaken h (by decide) le_rfl)
    0 0 0 (by decide) (by decide) 1
  have e : d.atom 0 0 0 1=1 := by simp [Frame.atom]
  rw [e,mul_one,norm_one,mul_one,center_apply,s.log,d.log_term,map_smul,
    smul_eq_mul,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2/3)] at v
  linarith only [v]

theorem nonresonant {n j k : ℕ} (nn : 1≤n) (a : 2≤n+j+k) (l : 1+j+k≤6*n+3)
    {D V : ℝ} (p : 0≤D) (v : 0≤V) (h : s.Osc n D) (q : s.Tilt n V) :
    |s.T n (d.atom 1 j k 1)| ≤ 3072*(D+V) := by
  have e := s.slow n j k
  have g : 0+j+k≤6*n+4 := by omega
  have t := unit_bound (n:=n) d.controlled_drift p (Frame.Dom.weaken h (by omega) le_rfl)
    (by decide) g (by omega)
  have u := unit_bound (n:=n) d.controlled_spin v (Frame.Dom.weaken q (by omega) le_rfl)
    (by decide) g (by omega)
  rw [center_apply,d.mean_act,map_smul,smul_eq_mul,eq_neg_of_add_eq_zero_left e] at t
  have w := Frame.half_index nn a
  have m : (0:ℝ)<(n+1:ℝ)/6 := by positivity
  apply le_of_mul_le_mul_left _ m
  apply (mul_le_mul_of_nonneg_right w (abs_nonneg _)).trans
  rw [←abs_of_pos (m.trans_le w),←abs_mul]
  have z := (abs_sub _ _).trans (add_le_add (show |-(s.B n (d.act d.spin n 0 j k 1 0))| ≤ 512*(n+1:ℝ)*V
    by rw [abs_neg];exact u) t)
  rw [sub_sub_cancel] at z
  exact z.trans (le_of_eq (by ring))

end Laws

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Laws.resonant
#print axioms ClosedSimilarity.Limits.Exponential.Laws.nonresonant
