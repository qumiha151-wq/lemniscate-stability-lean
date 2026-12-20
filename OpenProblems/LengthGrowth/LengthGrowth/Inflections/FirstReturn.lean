import LengthGrowth.Inflections.StableQuarter

/-! # The first zero after a negative value fixes the orientation of every later crossing -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

variable {a : Profile} {f g : ℝ → ℝ} {L δ ε : ℝ}

theorem OrderedZeros.after_negative (o : OrderedZeros f g L)
    (u : ∀ x, HasDerivAt f (g x) x) (p : 0 ≤ δ) (l : δ < L)
    (v : f δ < 0) (w : 0 < f L) :
    ∃ s ∈ Ioo δ L, 0 < g s ∧ ∀ x ∈ Icc δ L, f x = 0 ↔ x = s := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (u x).continuousAt
  have k : IsCompact (Icc δ L ∩ {s | f s = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  obtain ⟨x,i,e⟩ := intermediate_value_Icc l.le c.continuousOn
    (show (0:ℝ) ∈ Icc (f δ) (f L) from ⟨v.le,w.le⟩)
  obtain ⟨s,⟨⟨h,j⟩,(m : f s = 0)⟩,b⟩ := k.exists_isLeast ⟨x,i,e⟩
  have d := h.lt_of_ne (by rintro rfl; exact v.ne m)
  obtain ⟨t,r,a⟩ := o s ⟨p.trans h,j⟩ m
  have z : 0 < g s := by
    by_contra! n
    have q : g s < 0 := n.lt_of_ne (by intro eq; rw [eq,mul_zero] at a; exact a.false)
    obtain ⟨y,hy,iy⟩ := ((below_left (f:=fun x => -f x) (by simp [m]) (u s).neg
      (neg_pos.mpr q)).and (eventually_mem_set.mpr (Ioo_mem_nhdsLT d))).exists
    obtain ⟨x',i',e'⟩ := intermediate_value_Icc iy.1.le c.continuousOn
      (show (0:ℝ) ∈ Icc (f δ) (f y) from ⟨v.le,(neg_neg_iff_pos.mp hy).le⟩)
    exact (i'.2.trans_lt iy.2).not_ge (b (a:=x') ⟨⟨i'.1,i'.2.trans (iy.2.le.trans j)⟩,e'⟩)
  have q : 0 < draw alpha t := pos_of_mul_pos_left a z.le
  refine ⟨s,⟨d,j.lt_of_ne (by rintro rfl; exact w.ne' m)⟩,z,fun y iy => ⟨fun hy => ?_,by
    rintro rfl; exact m⟩⟩
  apply (b (a:=y) ⟨iy,hy⟩).eq_or_lt.resolve_right ?_ |>.symm
  intro a'
  apply no_two_up a' c m hy
  intro x' i' e'
  obtain ⟨t',r',a''⟩ := o x' ⟨(p.trans h).trans i'.1,i'.2.trans iy.2⟩ e'
  have j' := alpha_order (show Barrier.clock t ≤ Barrier.clock t' by rw [r,r']; exact i'.1)
  exact ⟨g x',pos_of_mul_pos_right a'' (q.le.trans j'),u x'⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.OrderedZeros.after_negative
