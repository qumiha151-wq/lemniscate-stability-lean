import SolitonClassification.Sheets.OrientedLimits

/-! # A unique transverse crossing for every ordinary phase separation -/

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

namespace Series

open LocalArc
variable {f g : ℕ → Track} {z : Frame} {b t r : ℝ}

theorem Moving.increasing (h : Moving f z) (i : 0<z.1.2)
    (j : t∈Ioo (-crest) crest) (k : t≠0) :
    ∃ J∈𝓝 t, ∀ᶠ n in atTop, Increasing (f n) J := by
  have a := factor_pos i
  have m := (zero_rise (Ioo_subset_Icc_self j)).not.mpr k
  have u := rising j
  obtain ⟨x,y⟩ := h.speed t
  obtain ⟨J,e,p⟩ := small_product (P:=fun n v =>
    0<deriv (f n).X v ∧ 0<deriv (f n).Y v)
    ((x.eventually (lt_mem_nhds (by positivity))).and
      (y.eventually (lt_mem_nhds (by positivity))))
  exact ⟨J,e,(p.and h.diff).mono fun n q =>
    ⟨q.2.1,q.2.2,fun s l => (q.1 s l).1,fun s l => (q.1 s l).2⟩⟩

theorem restrict_rise {F : Track} {I J : Set ℝ} (h : Increasing F I) (i : J ⊆ I) :
    Increasing F J := ⟨h.dx,h.dy,fun a k => h.x a (i k),fun a k => h.y a (i k)⟩

theorem ordinary_crossing (h : Centered f z 0) (k : Centered g z (leadGap z r))
    (i : 0<z.1.2) (j : t∈Ioo (-crest) crest) (e : label t=r)
    (a : Moving f z) (b : Moving g z) (w : r≠1/2) :
    Stable f (reverse g) t := by
  have u := (label_half t).not.mp (e.symm ▸ w)
  obtain ⟨I,v,x⟩ := a.increasing i j u
  obtain ⟨J,p,y⟩ := b.backwards.increasing i j u
  apply (h.pair k i j e).regular (inter_mem v p)
  filter_upwards [x,y] with _ x₁ y₁
  exact ⟨restrict_rise x₁ (inter_subset_left ..),restrict_rise y₁ (inter_subset_right ..)⟩

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.ordinary_crossing
