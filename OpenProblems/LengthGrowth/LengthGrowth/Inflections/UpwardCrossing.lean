import LengthGrowth.Barrier.Profile

/-! # Two consecutive upward crossings force a non-upward zero between them -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

variable {f : ℝ → ℝ} {a b c : ℝ}

theorem above_right (e : f a = 0) (h : HasDerivAt f c a) (p : 0 < c) :
    ∀ᶠ x in 𝓝[>] a, 0 < f x := by
  filter_upwards [(h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)).eventually
    (lt_mem_nhds p),self_mem_nhdsWithin] with x g i
  change 0 < slope f a x at g
  rw [slope_def_field,e,sub_zero] at g
  rw [lt_div_iff₀ (sub_pos.mpr (show a < x from i)),zero_mul] at g
  exact g

theorem below_left (e : f a = 0) (h : HasDerivAt f c a) (p : 0 < c) :
    ∀ᶠ x in 𝓝[<] a, f x < 0 := by
  filter_upwards [(h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE a)).eventually
    (lt_mem_nhds p),self_mem_nhdsWithin] with x g i
  change 0 < slope f a x at g
  rw [slope_def_field,e,sub_zero,lt_div_iff_of_neg (sub_neg.mpr (show x < a from i)),zero_mul] at g
  exact g

theorem no_two_up (i : a < b) (u : Continuous f) (v : f a = 0) (w : f b = 0)
    (d : ∀ x ∈ Icc a b, f x = 0 → ∃ r, 0 < r ∧ HasDerivAt f r x) : False := by
  obtain ⟨r,p,h⟩ := d a (left_mem_Icc.mpr i.le) v
  obtain ⟨x,m,n⟩ := ((above_right v h p).and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT i))).exists
  have k : IsCompact (Icc x b ∩ {y | f y ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le u continuous_const)
  obtain ⟨y,⟨⟨l,j⟩,t⟩,g⟩ := k.exists_isLeast
    ⟨b,right_mem_Icc.mpr n.2.le,w.le⟩
  have q : x < y := l.lt_of_ne (by rintro rfl; exact not_le.mpr m t)
  have e : ∀ᶠ z in 𝓝[<] y, f z < 0 := by
    rcases (show f y ≤ 0 from t).eq_or_lt with e|e
    · obtain ⟨s,v',w'⟩ := d y ⟨n.1.le.trans l,j⟩ e
      exact below_left e w' v'
    exact (u.continuousAt.continuousWithinAt).eventually (gt_mem_nhds e)
  obtain ⟨z,bz,iz⟩ := (e.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT q))).exists
  exact iz.2.not_ge (g (a:=z) ⟨⟨iz.1.le,iz.2.le.trans j⟩,bz.le⟩)

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.above_right
#print axioms LengthGrowth.Inflections.below_left
#print axioms LengthGrowth.Inflections.no_two_up
