import SolitonClassification.Counting.StartSurvey

/-! # Uniform half-cell and turn control for every primitive high-stress profile -/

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

theorem grid_threshold {N : ℕ} {δ : ℝ} (i : 0<N) (j : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress →
      ∀ M : ℕ, Periods N M p → ∀ g : p.slow.Chart, ∃ d, Grid g d N M := by
  apply by_large_sequence
  intro p h z
  push Not at z
  choose M y g w using fun n => (z n).2
  have b (n) := (z n).1
  obtain ⟨φ,Y,W,L,f,a,l,e,_,m,u,_⟩ :=
    fixed_turn j h (fun n => stress_lower (b n)) N (fun n => (y n).winding)
  obtain ⟨S,o⟩ := high_safe j
  have v := h.comp f.tendsto_atTop
  let s : Series := ⟨p ∘ φ,fun n => g (φ n),v,coefficients a,
    (v.eventually (eventually_ge_atTop S)).mono fun n t => o _ t (b (φ n)) _⟩
  obtain ⟨σ,k⟩ := e.signed
  obtain ⟨α,d,r⟩ := get_launch (s:=s) j (fun n => b (φ n)) a e k
  have t : Turns s σ (ratio Y) N (M ∘ φ) :=
    ⟨i,e.ratio_bounds.1,k.1,all_turns (s:=s) i (fun n => y (φ n)) u.changes,
      fun n => (y (φ n)).prime,fun n => (y (φ n)).toCounted.runs _,
      signed_winding i (fun n => (y (φ n)).winding) a e l m k⟩
  let c : Survey N := ⟨s,σ,ratio Y,-crest,M ∘ φ,α,d,t,r⟩
  obtain ⟨n,C⟩ := c.grid.exists
  exact w (φ n) _ C

theorem primitive_grid {N : ℕ} {δ : ℝ} (i : 0<N) (j : 0<δ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → First p →
      |p.rotation|=N*(2*π) → ∃ M, Periods N M p ∧ ∃ g : p.slow.Chart, ∃ d, Grid g d N M := by
  obtain ⟨A,a⟩ := primitive_periods j i
  obtain ⟨B,b⟩ := high_chart j
  obtain ⟨C,c⟩ := grid_threshold i j
  refine ⟨max (max A B) C,?_⟩
  intro p h z r v
  obtain ⟨u,w⟩ := max_le_iff.mp h
  obtain ⟨M,m⟩ := a p (le_of_max_le_left u) z r v
  obtain ⟨g⟩ := b p (le_of_max_le_right u) z
  exact ⟨M,m,g,c p w z M m g⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.grid_threshold
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.primitive_grid
