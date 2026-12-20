import SolitonClassification.Sheets.OrdinateInverse

/-! # Meet two graphs by matching ordinates then testing the endpoint signs -/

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

structure Regular (f : Track) (I : Set ℝ) : Prop where
  cx : Continuous f.X
  cy : Continuous f.Y
  rise : StrictMonoOn f.Y I

theorem graph_meeting {f g : Track} {a b l r : ℝ}
    (u : a≤b) (v : l≤r) (h : Regular f (Icc a b)) (k : Regular g (Icc l r))
    (x : g.Y l≤f.Y a) (y : f.Y b≤g.Y r)
    (s : ∀ t∈Icc l r, g.Y t=f.Y a → f.X a+g.X t≤0)
    (t : ∀ t∈Icc l r, g.Y t=f.Y b → 0≤f.X b+g.X t) :
    ∃ i∈Icc a b, ∃ j∈Icc l r, Hit f g i j := by
  have p : a∈Icc a b := left_mem_Icc.mpr u
  have q : b∈Icc a b := right_mem_Icc.mpr u
  obtain ⟨z,d,e⟩ := solve_ordinate (I:=Icc a b) h.cy k.cy k.rise v (fun w i =>
    ⟨x.trans (h.rise.monotoneOn p i i.1),(h.rise.monotoneOn i q i.2).trans y⟩)
  obtain ⟨i,m,j⟩ := intermediate_value_Icc u
    (h.cx.continuousOn.add (k.cx.comp_continuousOn d)) (show (0:ℝ) ∈
    Icc (f.X a+g.X (z a)) (f.X b+g.X (z b)) from
    ⟨s _ (e a p).1 (e a p).2,t _ (e b q).1 (e b q).2⟩)
  exact ⟨i,m,z i,(e i m).1,j,(e i m).2.symm⟩

theorem compact_event {α : Type} [TopologicalSpace α] {I : Set α} (i : IsCompact I)
    {P : ℕ → α → Prop} (h : ∀ t∈I, ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 t, P z.1 z.2) :
    ∀ᶠ n in atTop, ∀ t∈I, P n t := by
  have e : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝ˢ I, P z.1 z.2 := by
    rw [i.prod_nhdsSet_eq_biSup,eventually_iSup]
    exact fun t => eventually_iSup.mpr (h t)
  obtain ⟨_,a,_,b,c⟩ := eventually_prod_iff.mp e
  exact a.mono fun _ r _ v => c r (subset_of_mem_nhdsSet b v)

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.graph_meeting
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.compact_event
