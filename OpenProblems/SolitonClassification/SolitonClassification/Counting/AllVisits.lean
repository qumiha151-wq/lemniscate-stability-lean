import SolitonClassification.Counting.FirstWaveRange

/-! # Uniformity over all wave indices and all turn strips -/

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

namespace Counting
open Series

def Row {p : Profile} (g : p.slow.Chart) (d : ℝ) (N M : ℕ) := ∀ k<N, Correct g d N M k

variable {N k : ℕ}
namespace Survey
variable (b : Survey N)

theorem uniform (i : k<N) :
    ∀ᶠ n in atTop, ∀ m∈Ico (b.M n) (2*b.M n),
      Correct (b.s.g n) (Cycles.duration (b.s.p n) m+b.d n) N (b.M n) k := by
  by_contra! h
  obtain ⟨φ,f,p⟩ := extraction_of_frequently_atTop h
  choose m x y using p
  obtain ⟨T,l,ψ,g,w⟩ := (b.sub f).wave_subsequence (m:=m) x
  let c := (b.sub f).sub g
  obtain ⟨r,τ,j,u⟩ := c.fixed_residue i
  let v : Visit N k r := ⟨c.sub j,i,u,m ∘ ψ ∘ τ,T,
    ⟨w.1.comp j.tendsto_atTop,w.2.comp j.tendsto_atTop⟩,l⟩
  obtain ⟨n,q⟩ := v.correct.exists
  exact y (ψ (τ n)) q

theorem rows :
    ∀ᶠ n in atTop, ∀ m∈Ico (b.M n) (2*b.M n),
      Row (b.s.g n) (Cycles.duration (b.s.p n) m+b.d n) N (b.M n) := by
  have h : ∀ᶠ n in atTop, ∀ k∈Finset.range N, ∀ m∈Ico (b.M n) (2*b.M n),
      Correct (b.s.g n) (Cycles.duration (b.s.p n) m+b.d n) N (b.M n) k :=
    (Finset.eventually_all _).mpr fun _ i => b.uniform (Finset.mem_range.mp i)
  exact h.mono fun _ k m j l i => k l (Finset.mem_range.mpr i) m j

end Survey

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Survey.rows
