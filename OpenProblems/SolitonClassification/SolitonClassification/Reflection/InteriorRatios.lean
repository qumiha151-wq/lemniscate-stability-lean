import SolitonClassification.Reflection.ClosingSequences

/-! # Realizing the entire interior angle law by primitive closed expanders -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Axes

def shift (P : ℕ → Journey) (j : ℕ) := (j:ℝ)^2*((P j).turn/π-1)

theorem all_ratios {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∃ (P : ℕ → Journey) (M N : ℕ → ℕ) (X : ℕ → Profile), Laps a P M N X ∧
      Tendsto (shift P) atTop (𝓝 (angle a)) ∧ Tendsto N atTop atTop ∧
      ∀ᶠ j in atTop, j≤N j ∧ (N j=2*M j+1 ∨ 2*M j=N j+1) := by
  obtain ⟨T,u,H,Z,f,e,c⟩ := shoot i
  obtain ⟨P,s,k⟩ := f.sequence
  obtain ⟨w,v⟩ := choose_tail
    (fun j (b : ℕ × ℕ) => j≤b.2 ∧ OddTurn (P j).turn b.1 b.2) (by
      filter_upwards [k,c] with j l o
      obtain ⟨m,n,t,r⟩ := o
      rw [l]
      exact ⟨(m,n),t,r⟩)
  obtain ⟨X,h⟩ := lift_laps (M:=fun j => (w j).1) (N:=fun j => (w j).2)
    s (v.mono fun _ p => p.2.1)
  refine ⟨P,_,_,X,h,?_,tendsto_atTop_mono' atTop (v.mono fun _ p => p.1) tendsto_id,
    v.mono fun _ p => ⟨p.1,p.2.2⟩⟩
  rw [←e]
  refine ((T.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top).congr' ?_
  filter_upwards [k,f.actual] with j l o
  rw [shift,l]
  exact o.2.2.2.symm

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.all_ratios
