import SolitonClassification.Mirror.LapLimits

/-! # Extraction of an oriented axis without fixing the location of the mark -/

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

namespace LongSeries
variable {δ : ℝ} {N : ℕ} {p : ℕ → Profile} {M : ℕ → ℕ} (v : LongSeries δ N p M)
include v

theorem extract {φ : ℕ → ℕ} (i : StrictMono φ) :
    LongSeries δ N (p ∘ φ) (M ∘ φ) :=
  ⟨v.pos,v.large.comp i.tendsto_atTop,fun _ => v.stress _,fun _ => v.counted _,fun _ => v.long _⟩

theorem marked {x : ℕ → ℝ} (o : ∀ n, Origin (p n) (x n))
    {σ : ℝ} (h : Sign σ) (r : ∀ n, (p n).rotation=σ*N*(2*π)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t, Axis t ∧
      Tendsto (fun n => measures (p (φ n)) (x (φ n))) atTop (𝓝 (0,σ*t,level t)) := by
  obtain ⟨φ,Y,W,L,i,a,l,e,_⟩ := turn_subsequence v.pos v.large (fun n => (v.returns n).lower)
    (fun n => (v.counted n).winding.le)
  obtain ⟨s,j⟩ := (v.extract i).rotating a e l h (fun n => r (φ n))
  obtain ⟨ψ,k,t,b,u⟩ := compact_mark a e s j l (x:=x ∘ φ) (fun _ => o _)
  exact ⟨φ ∘ ψ,i.comp k,t,b,u⟩

end LongSeries

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.extract
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.marked
