import SolitonClassification.Mirror.MarkParity

/-! # Four marked constructions for every sufficiently large coprime inflection count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

structure Grid (σ a : ℝ) (N : ℕ) (U V : ℕ → Journey) : Prop where
  winding : 0<N
  odd : Run σ a (2*N) U
  even : Run σ a N V

def RealizedAt (σ B : ℝ) (N M n j d : ℕ) (p : Journey) :=
  p.j=j ∧ ∃ w : Wind σ N M d p, Marked σ N M w.actual ∧ B<w.actual.H ∧
    w.actual.SupportLap (p.length/w.actual.A) ∧
    w.actual.totalTurn (p.length/w.actual.A)=angleGoal σ n

theorem Grid.laps {σ a : ℝ} {N : ℕ} {U V : ℕ → Journey}
    (g : Grid σ a N U V) (B : ℝ) :
    ∀ᶠ M in atTop, Nat.Coprime N M →
      RealizedAt σ B N M (quarters N M) (oscillations M) (copies M) (combine U V M) := by
  apply switch (F:=RealizedAt σ B N)
  · filter_upwards [g.odd.index,g.odd.laps g.winding (by decide : 0<1) (by ring) B]
      with j b e M h k
    exact ⟨b,e M h k⟩
  filter_upwards [g.even.index,g.even.laps g.winding (by decide : 0<2) rfl B]
    with j b e M h k
  exact ⟨b,e M h k⟩

theorem four_closures {σ a : ℝ} {N : ℕ} (i : 0<N) (h : Sign σ) (b : Axis a) :
    ∃ U V, Grid σ a N U V ∧ ∀ B, ∀ᶠ M in atTop, Nat.Coprime N M →
      RealizedAt σ B N M (quarters N M) (oscillations M) (copies M) (combine U V M) := by
  obtain ⟨U,r⟩ := construct h b (show 0<2*N by positivity)
  obtain ⟨V,s⟩ := construct h b i
  have e : Grid σ a N U V := ⟨i,r,s⟩
  exact ⟨U,V,e,e.laps⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Grid.laps
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.four_closures
