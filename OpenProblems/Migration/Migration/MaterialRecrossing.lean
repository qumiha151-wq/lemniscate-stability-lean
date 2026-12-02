import Migration.LocalizedFirstVariation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.MaterialRecrossing

/-- The two closed quadrants in which the product is nonnegative meet only at zero. -/
theorem negative_product_on_component {X : Type*} [TopologicalSpace X] {K : Set X}
    (conn : IsPreconnected K) {F n : X→ℝ} (fc : ContinuousOn F K) (nc : ContinuousOn n K)
    (neg : ∃p∈K,F p<0) (pos : ∃p∈K,0<F p)
    (avoid : ∀p∈K,F p=0 → n p≠0) : ∃p∈K,F p*n p<0 := by
  by_contra bad
  push Not at bad
  obtain ⟨a,ha,fa⟩ := neg
  obtain ⟨b,hb,fb⟩ := pos
  have na : n a ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge (bad a ha)) (mul_neg_of_neg_of_pos fa h)
  have nb : 0 ≤ n b := by
    by_contra! h
    exact (not_lt_of_ge (bad b hb)) (mul_neg_of_pos_of_neg fb h)
  obtain ⟨p,hp,eq⟩ := conn.intermediate_value ha hb (fc.add nc)
    (show 0 ∈ Icc (F a+n a) (F b+n b) from ⟨by linarith,by linarith⟩)
  change F p+n p=0 at eq
  have sq : F p^2≤0 := by nlinarith [bad p hp,congrArg (fun z : ℝ=>F p*z) eq]
  have zero : F p=0 := by nlinarith [sq_nonneg (F p)]
  exact avoid p hp zero (by linarith)

/-- A positive-time derivative gives strict height samples on either side. -/
theorem straddle_of_positive_derivative {f : ℝ→ℝ} {a r b v : ℝ}
    (ar : a<r) (rb : r<b) (d : HasDerivAt f v r) (vp : 0<v) :
    ∃l∈Ioo a r,∃h∈Ioo r b,f l<f r ∧ f r<f h := by
  obtain ⟨dl,dr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp d
  have lft : ∀ᶠ l in 𝓝[<] r, l∈Ioo a r ∧ 0<slope f r l :=
    Filter.Eventually.and (Ioo_mem_nhdsLT ar) (dl.eventually (lt_mem_nhds vp))
  have rgt : ∀ᶠ h in 𝓝[>] r, h∈Ioo r b ∧ 0<slope f r h :=
    Filter.Eventually.and (Ioo_mem_nhdsGT rb) (dr.eventually (lt_mem_nhds vp))
  obtain ⟨l,hl,sl⟩ := lft.exists
  obtain ⟨h,hh,sh⟩ := rgt.exists
  rw [slope_comm] at sl
  exact ⟨l,hl,h,hh,(slope_pos_iff_of_le hl.2.le).mp sl,(slope_pos_iff_of_le hh.1.le).mp sh⟩

/-- Three distinct visits of one material trajectory follow from four alternating heights. -/
theorem three_level_visits {f : ℝ→ℝ} {a l h b c : ℝ}
    (al : a<l) (lh : l<h) (hb : h<b) (fc : ContinuousOn f (Icc a b))
    (start : c<f a) (low : f l<c) (high : c<f h) (finish : f b<c) :
    ∃r₁∈Ioo a l,∃r₂∈Ioo l h,∃r₃∈Ioo h b, f r₁=c ∧ f r₂=c ∧ f r₃=c := by
  have piece {s t : ℝ} (left : a≤s) (right : t≤b) : ContinuousOn f (Icc s t) :=
    fc.mono (fun u hu=>⟨left.trans hu.1,hu.2.trans right⟩)
  obtain ⟨r₁,h₁,e₁⟩ := intermediate_value_Icc' al.le (piece le_rfl (lh.trans hb).le)
    (show c∈Icc (f l) (f a) from ⟨low.le,start.le⟩)
  obtain ⟨r₂,h₂,e₂⟩ := intermediate_value_Icc lh.le (piece al.le hb.le)
    (show c∈Icc (f l) (f h) from ⟨low.le,high.le⟩)
  obtain ⟨r₃,h₃,e₃⟩ := intermediate_value_Icc' hb.le (piece (al.trans lh).le le_rfl)
    (show c∈Icc (f b) (f h) from ⟨finish.le,high.le⟩)
  exact ⟨r₁,⟨lt_of_le_of_ne h₁.1 (fun e=>start.ne (e ▸ e₁).symm),
    lt_of_le_of_ne h₁.2 (fun e=>low.ne (e ▸ e₁))⟩,
    r₂,⟨lt_of_le_of_ne h₂.1 (fun e=>low.ne (e ▸ e₂)),
    lt_of_le_of_ne h₂.2 (fun e=>high.ne (e ▸ e₂).symm)⟩,
    r₃,⟨lt_of_le_of_ne h₃.1 (fun e=>high.ne (e ▸ e₃).symm),
    lt_of_le_of_ne h₃.2 (fun e=>finish.ne (e ▸ e₃))⟩,e₁,e₂,e₃⟩

end MigrationGeometry.MaterialRecrossing
#print axioms MigrationGeometry.MaterialRecrossing.negative_product_on_component
#print axioms MigrationGeometry.MaterialRecrossing.straddle_of_positive_derivative
#print axioms MigrationGeometry.MaterialRecrossing.three_level_visits

