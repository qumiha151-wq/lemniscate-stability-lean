import LengthGrowth.Inflections.TwoSides

/-! # Uniform transversality near every zero and exclusion of both tails -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

variable {a : Profile} {f g : ℝ → ℝ} {L δ ε : ℝ}

theorem Clear.slope_gap (h : Clear a) {s z : ℝ} (i : 0 ≤ s) (v : |a.k s| ≤ 1/100)
    (w : s < 48 → |z-a.p s| ≤ 1/100) : s < 48 ∧ 9/800 < |z| := by
  have r := lt_of_not_ge fun k : 48 ≤ s => by linarith [h.tail s k, (abs_le.mp v).2]
  refine ⟨r,?_⟩
  obtain ⟨t,_,_,b⟩ := h.local_bound s ⟨i,r.le⟩
  have e := mul_le_mul (beta_light.bound t) v (abs_nonneg _) (by norm_num)
  have c := mul_le_mul (alpha_light.bound t) (w r) (abs_nonneg _) (by norm_num)
  have m := mul_le_mul_of_nonneg_right (alpha_light.bound t) (abs_nonneg z)
  rw [← abs_mul] at e c m
  linarith only [b,(abs_le.mp e).2,(abs_le.mp c).1,(abs_le.mp m).2]

theorem Clear.transverse (h : Clear a) (ha : Matching.Front a) {s x : ℝ}
    (v : |a.k s| ≤ 1/100) (w : s ∈ Icc (-48:ℝ) 48 → |x-a.p s| ≤ 1/100) :
    |s| < 48 ∧ 9/800 < |x| := by
  rcases le_total 0 s with i|i
  · rw [abs_of_nonneg i]
    exact h.slope_gap i v (fun r => w ⟨by linarith,r.le⟩)
  rw [abs_of_nonpos i]
  apply h.slope_gap (neg_nonneg.mpr i) (by rwa [(ha.parity s).1, abs_neg])
  intro r
  rw [(ha.parity s).2.1]
  exact w ⟨by linarith,by linarith⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Clear.slope_gap
#print axioms LengthGrowth.Inflections.Clear.transverse
