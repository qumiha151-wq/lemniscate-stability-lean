import SolitonClassification.Mirror.PhysicalMarks

/-! # The noncircular stress cutoff and both physical marks on every coprime grid -/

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

namespace Grid
variable {σ a : ℝ} {N : ℕ} {U V : ℕ → Journey} (g : Grid σ a N U V)
include g

theorem levels {ε : ℝ} (i : 0<ε) :
    ∀ᶠ M in atTop, Nat.Coprime N M →
      Levels a ε (quarters N M) (combine U V M) := by
  apply switch (F:=fun _ n _ _ p => Levels a ε n p)
  · exact (g.odd.levels i).mono fun _ k _ _ _ => k
  exact (g.even.levels i).mono fun _ k _ _ _ => k

theorem above (B : ℝ) {δ ε : ℝ} (u : δ<target^2) (i : 0<ε) :
    ∀ᶠ M in atTop, Nat.Coprime N M →
      ∃ w : Wind σ N M (copies M) (combine U V M), Marked σ N M w.actual ∧
        B<w.actual.H ∧ δ<w.actual.minimumStress ∧
        Locations a ε (quarters N M) (oscillations M) (combine U V M).length w.actual := by
  filter_upwards [g.laps B,g.levels i,g.levels (sub_pos.mpr u)] with M p r s c
  obtain ⟨y,w,l,b,_⟩ := p c
  have v := w.locations (r c)
  rw [y] at v
  refine ⟨w,l,b,?_,v⟩
  linarith [(abs_lt.mp (w.locations (s c)).stress).1]

end Grid

theorem all_markings {N : ℕ} (i : 0<N) (B : ℝ) {δ ε : ℝ} (d : δ<target^2) (b : 0<ε) :
    ∀ᶠ M in atTop, Nat.Coprime N M → ∀ σ a, Sign σ → Axis a →
      ∃ p : Journey, ∃ w : Wind σ N M (copies M) p, Marked σ N M w.actual ∧
        B<w.actual.H ∧ δ<w.actual.minimumStress ∧
        Locations a ε (quarters N M) (oscillations M) p.length w.actual := by
  obtain ⟨_,_,j,_⟩ := four_closures i (show Sign 1 from .inl rfl) high
  obtain ⟨_,_,k,_⟩ := four_closures i (show Sign 1 from .inl rfl) low
  obtain ⟨_,_,r,_⟩ := four_closures i (show Sign (-1) from .inr rfl) high
  obtain ⟨_,_,s,_⟩ := four_closures i (show Sign (-1) from .inr rfl) low
  filter_upwards [j.above B d b,k.above B d b,r.above B d b,s.above B d b]
    with M w x y z v σ a h l
  rcases h with rfl|rfl <;> rcases axes.mp l with rfl|rfl
  · exact ⟨_,w v⟩
  · exact ⟨_,x v⟩
  · exact ⟨_,y v⟩
  exact ⟨_,z v⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Grid.above
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.all_markings
