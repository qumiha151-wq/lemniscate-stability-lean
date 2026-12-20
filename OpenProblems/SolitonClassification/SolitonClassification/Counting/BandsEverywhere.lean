import SolitonClassification.Counting.AngleBands

/-! # Uniform control over all returning turns and all half-waves. -/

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

def BandRow {p : Profile} (g : p.slow.Chart) (d : ℝ) (N M : ℕ) (K : ℝ) :=
  ∀ k<N, 0<k → AngleBand g d N M k K

def BandGrid {p : Profile} (g : p.slow.Chart) (d : ℝ) (N M : ℕ) (K : ℝ) :=
  ∀ j<2*M, BandRow g (rowStart p d j) N M K

variable {N k : ℕ} {K : ℕ → ℝ}
namespace Survey
variable (b : Survey N) (h : Tendsto K atTop atTop)
include h

theorem uniform_band (i : k<N) (z : 0<k) :
    ∀ᶠ n in atTop, ∀ m∈Ico (b.M n) (2*b.M n),
      AngleBand (b.s.g n) (Cycles.duration (b.s.p n) m+b.d n) N (b.M n) k (K n) := by
  by_contra! y
  obtain ⟨φ,f,p⟩ := extraction_of_frequently_atTop y
  choose m x a using p
  obtain ⟨T,l,ψ,g,w⟩ := (b.sub f).wave_subsequence (m:=m) x
  let c := (b.sub f).sub g
  obtain ⟨r,τ,j,u⟩ := c.fixed_residue i
  let v : Visit N k r := ⟨c.sub j,i,u,m ∘ ψ ∘ τ,T,
    ⟨w.1.comp j.tendsto_atTop,w.2.comp j.tendsto_atTop⟩,l⟩
  obtain ⟨n,q⟩ := (v.band z (h.comp (f.comp (g.comp j)).tendsto_atTop)).exists
  exact a (ψ (τ n)) q

theorem all_bands :
    ∀ᶠ n in atTop, ∀ m∈Ico (b.M n) (2*b.M n),
      BandRow (b.s.g n) (Cycles.duration (b.s.p n) m+b.d n) N (b.M n) (K n) := by
  have w : ∀ᶠ n in atTop, ∀ k∈Finset.Ioo 0 N, ∀ m∈Ico (b.M n) (2*b.M n),
      AngleBand (b.s.g n) (Cycles.duration (b.s.p n) m+b.d n) N (b.M n) k (K n) :=
    (Finset.eventually_all _).mpr fun _ i =>
      b.uniform_band h (Finset.mem_Ioo.mp i).2 (Finset.mem_Ioo.mp i).1
  exact w.mono fun _ k m j l i a => k l (Finset.mem_Ioo.mpr ⟨a,i⟩) m j

theorem bands :
    ∀ᶠ n in atTop, BandGrid (b.s.g n) (b.s.nextWave b.d b.M n) N (b.M n) (K n) := by
  filter_upwards [b.all_bands h,b.next.all_bands h] with n e f j u
  have p : b.M n+j/2∈Ico (b.M n) (2*b.M n) := ⟨by omega,by omega⟩
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with a|a
  · rw [nextWave,a,row_start_even]
    exact e _ p
  · rw [nextWave,a,row_start_odd]
    exact f _ p

end Survey

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Survey.bands
