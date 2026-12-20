import SolitonClassification.Sheets.CrossingExists

/-! # A stable crossing is isolated and transverse in arbitrarily small fixed boxes -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace LocalArc

def GoodHit (f g : Track) (I : Set ℝ) :=
  HasHit f g I ∧ ∀ a∈I, ∀ b∈I, Hit f g a b → SimpleAt f g I a b

def Stable (f g : ℕ → Track) (t : ℝ) :=
  ∀ J∈𝓝 t, ∃ l r, t∈Ioo l r ∧ Icc l r ⊆ J ∧
    ∀ᶠ n in atTop, GoodHit (f n) (g n) (Icc l r)

theorem small_box {t : ℝ} {J : Set ℝ} (h : J∈𝓝 t) :
    ∃ l r, t∈Ioo l r ∧ Icc l r ⊆ J := by
  obtain ⟨a,b,i,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨l,u,v⟩ := exists_between i.1
  obtain ⟨r,w,z⟩ := exists_between i.2
  exact ⟨l,r,⟨v,w⟩,(Icc_subset_Ioo u z).trans k⟩

theorem small_product {t : ℝ} {P : ℕ → ℝ → Prop}
    (h : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 t, P z.1 z.2) :
    ∃ I∈𝓝 t, ∀ᶠ n in atTop, ∀ x∈I, P n x := by
  obtain ⟨_,a,b,d,k⟩ := eventually_prod_iff.mp h
  exact ⟨{x| b x},d,a.mono fun _ w _ i => k w i⟩

theorem strict_rise {F : ℝ → ℝ} {I : Set ℝ} (d : Differentiable ℝ F) (k : Convex ℝ I)
    (h : ∀ a∈I, 0<deriv F a) : StrictMonoOn F I :=
  strictMonoOn_of_deriv_pos k d.continuous.continuousOn fun a i => h a (interior_subset i)

theorem Control.regular {f : Track} {I : Set ℝ} {c C ε : ℝ} (h : Control f I c C ε)
    (i : 0<c) (k : Convex ℝ I) : Regular f I :=
  ⟨h.dx.continuous,h.dy.continuous,strict_rise h.dy k fun t a => i.trans_le (h.rise t a).1⟩

theorem Control.mono {f : Track} {I J : Set ℝ} {c C ε : ℝ} (h : Control f I c C ε)
    (j : J ⊆ I) : Control f J c C ε :=
  ⟨h.dx,h.dy,fun a i => h.low a (j i),fun a i => h.high a (j i),fun a i => h.rise a (j i)⟩

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.small_box
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.small_product
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Control.regular
