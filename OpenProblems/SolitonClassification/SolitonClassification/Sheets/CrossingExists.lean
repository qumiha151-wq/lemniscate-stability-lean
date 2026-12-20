import SolitonClassification.Sheets.MatchingLimits

/-! # Persistence needs only a strict sign change on the common ordinate -/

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

def HasHit (f g : Track) (I : Set ℝ) := ∃ a∈I, ∃ b∈I, Hit f g a b

theorem Paired.persist {f g : ℕ → Track} {A B Y : ℝ → ℝ} {l r t : ℝ}
    (h : Paired f g A B Y (Icc l r)) (i : t∈Ioo l r) (p : A t+B t=0)
    (m : StrictMonoOn (fun x => A x+B x) (Icc l r)) :
    ∀ᶠ n in atTop, HasHit (f n) (g n) (Icc l r) := by
  obtain ⟨a,w,e⟩ := exists_between i.1
  obtain ⟨b,j,k⟩ := exists_between i.2
  have v := le_of_lt (i.1.trans i.2)
  have u := le_of_lt (e.trans j)
  have z := Ioo_subset_Icc_self i
  have y : Icc a b ⊆ Icc l r := Icc_subset_Icc w.le k.le
  have x := y (left_mem_Icc.mpr u)
  have d := y (right_mem_Icc.mpr u)
  have V := (h.gy.point (left_mem_Icc.mpr v)).eventually_lt
    (h.fy.point x) (h.rise (left_mem_Icc.mpr v) x w)
  have W := (h.fy.point d).eventually_lt (h.gy.point (right_mem_Icc.mpr v))
    (h.rise d (right_mem_Icc.mpr v) k)
  have L : A a+B a<0 := lt_of_lt_of_eq (m x z e) p
  have R : 0<A b+B b := lt_of_eq_of_lt p.symm (m z d j)
  filter_upwards [h.reg,V,W,
    h.on_fiber isCompact_Icc x (P:=fun z => z≤0) (eventually_le_nhds L),
    h.on_fiber isCompact_Icc d (P:=fun z => 0≤z) (eventually_ge_nhds R)] with n q l₁ l₂ h₁ h₂
  obtain ⟨s,o,t,a,b⟩ := graph_meeting u v
    ⟨q.1.cx,q.1.cy,q.1.rise.mono y⟩ q.2 l₁.le l₂.le h₁ h₂
  exact ⟨s,y o,t,a,b⟩

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Paired.persist
