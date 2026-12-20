import LengthGrowth.Inflections.SingleCrossing

/-! # A fixed tube on a finite core suffices on every sufficiently long interval -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

variable {a : Profile} {f g : ℝ → ℝ} {L : ℝ}

theorem Clear.near_zero (h : Clear a) (u : 1/100 ≥ |f L - a.k L|)
    (v : 1/100 ≥ |g L - a.p L|) (w : f L = 0) (i : L ∈ Icc 0 48) :
    ∃ t, Barrier.clock t = L ∧ 0 < draw alpha t * g L := by
  obtain ⟨t,_,k,b⟩ := h.local_bound L i
  have z := mul_le_mul (alpha_light.bound t) v (abs_nonneg _) (by norm_num)
  have y := mul_le_mul (beta_light.bound t) u (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at z
  rw [w,zero_sub,abs_neg,← abs_mul] at y
  exact ⟨t,k,by linarith only [b,(abs_le.mp z).1,(abs_le.mp y).2]⟩

theorem Clear.stable (h : Clear a) (l : 48 ≤ L) (u : ∀ s, HasDerivAt f (g s) s)
    (v : f 0 = 0) (w : ∀ s ∈ Icc 0 L, |f s - a.k s| ≤ 1/100)
    (j : ∀ s ∈ Icc (0:ℝ) 48, |g s - a.p s| ≤ 1/100) :
    Single f g L := by
  have c : 0 < L := by linarith
  have t (s) (i : s ∈ Icc (48:ℝ) L) : 0 < f s := by
    have k := h.tail s i.1
    have b := (abs_le.mp (w s ⟨by linarith [i.1],i.2⟩)).1
    linarith
  refine OrderedZeros.single ?_ u c v (t L (right_mem_Icc.mpr l))
  intro s i e
  have x : s ∈ Icc (0:ℝ) 48 := ⟨i.1,le_of_not_gt fun r => (t s ⟨r.le,i.2⟩).ne' e⟩
  exact h.near_zero (w s i) (j s x) e x

theorem Clear.half_line (h : Clear a) (d : a.k 0 = 0) :
    ∃ s : ℝ, 0 < s ∧ s < 48 ∧ 0 < a.p s ∧
      ∀ x : ℝ, 0 ≤ x → (a.k x = 0 ↔ x = 0 ∨ x = s) := by
  have v := h.stable le_rfl a.dk d (by simp) (by simp)
  obtain ⟨s,i,p,r⟩ := v.other
  refine ⟨s,i.1,i.2,p,?_⟩
  intro x j
  rcases le_total x 48 with m|m
  · exact r x ⟨j,m⟩
  have b := h.tail x m
  simp [show a.k x ≠ 0 by linarith,show x ≠ 0 by linarith,show x ≠ s by linarith [i.2]]

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Clear.stable
#print axioms LengthGrowth.Inflections.Clear.half_line
