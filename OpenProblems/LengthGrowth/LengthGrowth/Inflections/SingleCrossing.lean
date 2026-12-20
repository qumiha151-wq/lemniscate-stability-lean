import LengthGrowth.Inflections.ProfileSeparation
import LengthGrowth.Inflections.UpwardCrossing

/-! # A monotone separator gives a unique noncentral simple zero -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

variable {f g : ℝ → ℝ} {L : ℝ}

/-- At zeros the derivative has the same sign as an increasing weight. -/
def OrderedZeros (f g : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ Icc 0 L, f x = 0 → ∃ t, Barrier.clock t = x ∧ 0 < draw alpha t * g x

structure Single (f g : ℝ → ℝ) (L : ℝ) : Prop where
  start : f 0 = 0
  negative : g 0 < 0
  other : ∃ s ∈ Ioo (0:ℝ) L, 0 < g s ∧
    ∀ x ∈ Icc 0 L, f x = 0 ↔ x = 0 ∨ x = s

theorem OrderedZeros.start (h : OrderedZeros f g L) (l : 0 < L) (e : f 0 = 0) :
    g 0 < 0 := by
  obtain ⟨t,v,b⟩ := h 0 (left_mem_Icc.mpr l.le) e
  have a := alpha_order (v.trans clock_zero.symm).le
  rw [alpha_formula 0, sub_zero, Real.cos_pi] at a
  exact lt_of_not_ge fun i => (mul_nonpos_of_nonpos_of_nonneg (by linarith : draw alpha t ≤ 0)
    i).not_gt b

theorem OrderedZeros.intermediate (h : OrderedZeros f g L)
    {x : ℝ} (i : x ∈ Ioc (0:ℝ) L) (e : f x = 0) (u : ∀ s, HasDerivAt f (g s) s)
    (a : f 0 = 0) : 0 < g x := by
  obtain ⟨t,d,b⟩ := h x ⟨i.1.le,i.2⟩ e
  by_contra! n
  have k : draw alpha t < 0 := lt_of_not_ge fun j =>
    (mul_nonpos_of_nonneg_of_nonpos j n).not_gt b
  have c : Continuous f := continuous_iff_continuousAt.mpr fun s => (u s).continuousAt
  apply no_two_up (f:=fun s => -f s) i.1 c.neg (by simp [a]) (by simp [e])
  intro y j hy
  obtain ⟨v,r,p⟩ := h y ⟨j.1,j.2.trans i.2⟩ (neg_eq_zero.mp hy)
  have m := (alpha_order (show Barrier.clock v ≤ Barrier.clock t by rw [r,d]; exact j.2)).trans k.le
  exact ⟨-g y,neg_pos.mpr (lt_of_not_ge fun z =>
    (mul_nonpos_of_nonpos_of_nonneg m z).not_gt p),(u y).neg⟩

theorem OrderedZeros.single (h : OrderedZeros f g L) (u : ∀ s, HasDerivAt f (g s) s)
    (l : 0 < L) (a : f 0 = 0) (b : 0 < f L) : Single f g L := by
  have w := h.start l a
  have c : Continuous f := continuous_iff_continuousAt.mpr fun s => (u s).continuousAt
  have d := above_right (f:=fun s => -f s) (by simp [a]) (u 0).neg (neg_pos.mpr w)
  obtain ⟨x,k,m⟩ := (d.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT l))).exists
  obtain ⟨s,i,e⟩ := intermediate_value_Icc m.2.le c.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f L) from ⟨(neg_pos.mp k).le,b.le⟩)
  have j : s ∈ Ioo (0:ℝ) L := ⟨m.1.trans_le i.1, i.2.lt_of_ne
    (fun v => by rw [v] at e; exact b.ne' e)⟩
  refine ⟨a,w,s,j,h.intermediate ⟨j.1,j.2.le⟩ e u a,?_⟩
  have impossible {r y : ℝ} (r0 : 0 < r) (yL : y ≤ L) (r1 : f r = 0) (y1 : f y = 0)
      (v : r < y) : False := by
    apply no_two_up v c r1 y1
    exact fun t ht et => ⟨g t,h.intermediate ⟨r0.trans_le ht.1,ht.2.trans yL⟩ et u a,u t⟩
  intro z hz
  constructor
  · intro z0
    rcases hz.1.eq_or_lt with r|r
    · exact Or.inl r.symm
    exact Or.inr (le_antisymm (not_lt.mp (impossible j.1 hz.2 e z0))
      (not_lt.mp (impossible r j.2.le z0 e)))
  rintro (rfl|rfl)
  · exact a
  exact e

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.OrderedZeros.single
