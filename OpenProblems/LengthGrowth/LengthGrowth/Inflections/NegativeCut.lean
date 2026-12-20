import LengthGrowth.Inflections.CutLevel

/-! # An explicit curvature gap at the cut, independent of the moving endpoints -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

variable {a : Profile} {f g : ℝ → ℝ} {L δ ε : ℝ}

theorem Clear.cut_gap (h : Clear a) (d : Cut δ) : 1/32 < |a.k δ| := by
  obtain ⟨t,_,m,u⟩ := h.local_bound δ ⟨d.1.le,d.2.1.le⟩
  obtain ⟨v,j,b⟩ := d.2.2
  have r := le_antisymm (alpha_order (m.trans j.symm).le) (alpha_order (j.trans m.symm).le)
  rw [r,b,zero_mul,zero_add] at u
  have e := mul_le_mul_of_nonneg_right (beta_light.bound t) (abs_nonneg (a.k δ))
  rw [← abs_mul] at e
  linarith only [u,e,le_abs_self (draw beta t * a.k δ)]

theorem Clear.cut_negative (h : Clear a) (d : Cut δ) (v : a.k 0 = 0) :
    a.k δ < -1/32 := by
  have o := (h.ordered (f:=a.k) (g:=a.p) le_rfl (by simp) (by simp)).1
  have p := o.start (by norm_num) v
  have c : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  have i : a.k δ < 0 := by
    by_contra! n
    obtain ⟨y,j,m⟩ := ((above_right (f:=fun x => -a.k x) (by simp [v])
      (a.dk 0).neg (neg_pos.mpr p)).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT d.1))).exists
    obtain ⟨x,e,r⟩ := intermediate_value_Icc m.2.le c.continuousOn
      (show (0:ℝ) ∈ Icc (a.k y) (a.k δ) from ⟨(neg_pos.mp j).le,n⟩)
    apply no_two_up (m.1.trans_le e.1) c.neg (by simp [v]) (by simp [r])
    intro s k b
    have j' := k.2.trans e.2
    exact ⟨-a.p s,neg_pos.mpr (d.down o ⟨k.1,j'.trans d.2.1.le⟩
      (neg_eq_zero.mp b) j'),(a.dk s).neg⟩
  have j := h.cut_gap d
  rw [abs_of_neg i] at j
  linarith

theorem Clear.positive_side (h : Clear a) (d : Cut δ) (v : a.k 0 = 0) (l : 48 ≤ L)
    (u : ∀ s, HasDerivAt f (g s) s)
    (w : ∀ s ∈ Icc 0 L, |f s - a.k s| ≤ 1/100)
    (j : ∀ s ∈ Icc (0:ℝ) 48, |g s - a.p s| ≤ 1/100) :
    f δ < 0 ∧ (∀ s ∈ Icc 0 δ, f s = 0 → g s < 0) ∧
      ∃ s ∈ Ioo δ L, 0 < g s ∧ ∀ x ∈ Icc δ L, f x = 0 ↔ x = s := by
  obtain ⟨o,p⟩ := h.ordered l w j
  have q := d.2.1.trans_le l
  have r : f δ < 0 := by linarith [h.cut_negative d v,(abs_le.mp (w δ ⟨d.1.le,q.le⟩)).2]
  exact ⟨r,fun _ i e => d.down o ⟨i.1,i.2.trans q.le⟩ e i.2,
    o.after_negative u d.1.le q r p⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Clear.cut_gap
#print axioms LengthGrowth.Inflections.Clear.cut_negative
#print axioms LengthGrowth.Inflections.Clear.positive_side
