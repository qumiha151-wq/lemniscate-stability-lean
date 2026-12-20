import SolitonClassification.Counting.AllVisits

/-! # Interleave the two starting zeros to cover a full period of cells -/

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

def rowStart (p : Profile) (d : ℝ) (j : ℕ) := arcTime p d (j*span)
def Grid {p : Profile} (g : p.slow.Chart) (d : ℝ) (N M : ℕ) :=
  ∀ j<2*M, Row g (rowStart p d j) N M

theorem row_start_even (p : Profile) (d : ℝ) (m j : ℕ) :
    rowStart p (Cycles.duration p m+d) (2*j)=Cycles.duration p (m+j)+d := by
  rw [rowStart,arcTime,duration_add,←time_waves p j]
  simp only [span,waves,windowTime,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem row_start_odd (p : Profile) (d : ℝ) (m j : ℕ) :
    rowStart p (Cycles.duration p m+d) (2*j+1)=
      Cycles.duration p (m+j)+(windowTime p span+d) := by
  rw [rowStart,arcTime,duration_add,←time_waves p j]
  simp only [span,waves,windowTime,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  ring

variable {N : ℕ}

def Survey.next (b : Survey N) : Survey N :=
  ⟨b.s,b.σ,b.t,b.θ+span,b.M,b.a,b.s.phaseShift b.d span,b.turns,
    b.start.sign,b.start.ratio,b.start.zero.next,b.s.launch_change b.start.start span,
    short_stays b.start.start b.start.crest one_pos span⟩

theorem Survey.grid (b : Survey N) :
    ∀ᶠ n in atTop, Grid (b.s.g n) (b.s.nextWave b.d b.M n) N (b.M n) := by
  filter_upwards [b.rows,b.next.rows] with n e f j u
  have h : b.M n+j/2∈Ico (b.M n) (2*b.M n) := ⟨by omega,by omega⟩
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with a|a
  · rw [nextWave,a,row_start_even]
    exact e _ h
  · rw [nextWave,a,row_start_odd]
    exact f _ h

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Survey.grid
