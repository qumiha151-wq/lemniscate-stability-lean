import SolitonClassification.Transverse.CorrectedPair

/-! # Uniform bounds on the moving sample space -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Sample where
  L : ℝ
  q : ℝ
  c : ℝ
  p : Trip L q c
  t : ℝ
  i : t ∈ Icc 0 rightTime

namespace Sample

def Bounded (a : Sample → ℂ) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖a x‖ ≤ C

theorem bound {a : Sample → ℂ} (C : ℝ) (h : ∀ x, ‖a x‖ ≤ C) : Bounded a :=
  ⟨max 1 C,le_max_left _ _,fun x => (h x).trans (le_max_right _ _)⟩

namespace Bounded
variable {a b : Sample → ℂ}

theorem fixed (c : ℂ) : Bounded (fun _ => c) := bound ‖c‖ (fun _ => le_rfl)

theorem add (h : Bounded a) (j : Bounded b) : Bounded (fun x => a x+b x) := by
  obtain ⟨C,_,e⟩ := h
  obtain ⟨D,_,g⟩ := j
  exact bound (C+D) fun x => (norm_add_le _ _).trans (add_le_add (e x) (g x))

theorem sub (h : Bounded a) (j : Bounded b) : Bounded (fun x => a x-b x) := by
  obtain ⟨C,_,e⟩ := h
  obtain ⟨D,_,g⟩ := j
  exact bound (C+D) fun x => (norm_sub_le _ _).trans (add_le_add (e x) (g x))

theorem mul (h : Bounded a) (j : Bounded b) : Bounded (fun x => a x*b x) := by
  obtain ⟨C,d,e⟩ := h
  obtain ⟨D,_,g⟩ := j
  exact bound (C*D) fun x => (norm_mul ..).le.trans
    (mul_le_mul (e x) (g x) (norm_nonneg _) (zero_le_one.trans d))

theorem div (h : Bounded a) (d : ℂ) : Bounded (fun x => a x/d) := by
  simp only [div_eq_mul_inv]
  exact h.mul (fixed _)

theorem sq (h : Bounded a) : Bounded (fun x => a x^2) := by
  simp only [pow_two]
  exact h.mul h

theorem star (h : Bounded a) : Bounded (fun x => conj (a x)) := by
  obtain ⟨C,d,e⟩ := h
  exact ⟨C,d,fun x => by simpa using e x⟩

end Bounded
end Sample

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Sample.Bounded.mul
