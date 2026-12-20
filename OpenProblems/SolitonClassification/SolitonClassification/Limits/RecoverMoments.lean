import SolitonClassification.Limits.MissingMode

/-! # Recover the full moment without a loss proportional to its order -/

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

theorem mean_bound {n i j k : ℕ} (nn : 1≤n) (a : i≤1) (l : i+j+k≤6*n+3)
    {D V : ℝ} (p : 0≤D) (v : 0≤V) (h : s.Osc n D) (q : s.Tilt n V) :
    |s.T n (d.atom i j k 1)| ≤ 3072*(D+V) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp a with rfl|rfl
  · rw [s.even,abs_zero];positivity
  by_cases z : 2≤n+j+k
  · exact s.nonresonant nn z l p v h q
  obtain ⟨rfl,rfl,rfl⟩ : n=1 ∧ j=0 ∧ k=0 := by omega
  exact (s.resonant p h).trans (by linarith)

theorem recover {n : ℕ} (nn : 1≤n)
    {D V : ℝ} (p : 0≤D) (v : 0≤V) (h : s.Osc n D) (q : s.Tilt n V) :
    s.Raw n (4096*(D+V)) := by
  intro i j k a l f
  have t := h i j k a (by omega) f
  rw [center_apply,d.avg_atom,map_smul,smul_eq_mul] at t
  have z := mul_le_mul (show |avg f|≤‖f‖ from avg_bound f)
    (s.mean_bound nn a l p v h q) (abs_nonneg _) (norm_nonneg _)
  rw [←abs_mul] at z
  have e := (abs_add_le _ _).trans (add_le_add t z)
  rw [sub_add_cancel] at e
  apply e.trans
  nlinarith only [mul_nonneg p (norm_nonneg f),mul_nonneg v (norm_nonneg f)]

theorem start {D V : ℝ} (p : 0≤D) (v : 0≤V) (h : s.Osc 0 D) (q : s.Tilt 1 V) :
    2*γ* |b| ≤ 512*D + fastCost*V/r := by
  have t := unit_bound (n:=0) (i:=0) (j:=0) (k:=1) (N:=4) d.controlled_drift p
    (Frame.Dom.weaken h (by decide) le_rfl) (by decide) (by decide) (by decide)
  simp only [Nat.cast_zero,zero_add,mul_one] at t
  have e := (abs_add_le _ _).trans (add_le_add t (s.first_bound v q))
  rw [eq_neg_of_add_eq_zero_left s.base,abs_neg,abs_mul,abs_of_pos γ_pos,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  exact (le_of_eq (by ring)).trans e

end Laws

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Laws.recover
#print axioms ClosedSimilarity.Limits.Exponential.Laws.start
