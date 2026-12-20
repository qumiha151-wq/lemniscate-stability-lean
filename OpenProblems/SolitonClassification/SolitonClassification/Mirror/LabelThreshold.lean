import SolitonClassification.Mirror.FindLabel

/-! # Uniform recovery of a label at every positive mirror mark -/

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

structure LongMark (B δ : ℝ) (N M : ℕ) (p : Profile) (x : ℝ) : Prop where
  high : B≤p.H
  stress : δ≤p.minimumStress
  counted : Counted N M p
  long : ¬p.TwoRoots
  origin : Origin p x

theorem sign_threshold {δ : ℝ} (d : 0<δ) {N : ℕ} (j : 0<N) {σ : ℝ} (h : Sign σ) :
    ∃ B, ∀ (p : Profile) (x : ℝ) (M : ℕ), LongMark B δ N M p x →
      p.rotation=σ*N*(2*π) → Located σ N M p x := by
  by_contra! b
  choose p x M v r c using fun n : ℕ => b n
  have a : LongSeries δ N p M := ⟨d,tendsto_atTop_mono (fun n => (v n).high)
    tendsto_natCast_atTop_atTop,fun n => (v n).stress,fun n => (v n).counted,fun n => (v n).long⟩
  obtain ⟨n,q⟩ := a.locates (fun n => (v n).origin) j h r
  exact c n q

def Resolves (B δ : ℝ) (N : ℕ) :=
  ∀ {p : Profile} {x : ℝ} {M : ℕ}, LongMark B δ N M p x →
    ∀ {σ : ℝ}, Sign σ → p.rotation=σ*N*(2*π) → Located σ N M p x

theorem label_threshold {δ : ℝ} (d : 0<δ) {N : ℕ} (j : 0<N) :
    ∃ B, ∀ R≥B, Resolves R δ N := by
  obtain ⟨S,s⟩ := sign_threshold d j (show Sign 1 from .inl rfl)
  obtain ⟨T,t⟩ := sign_threshold d j (show Sign (-1) from .inr rfl)
  refine ⟨max S T,?_⟩
  intro R v p x M u σ h r
  rcases h with rfl|rfl
  · exact s _ _ _ {u with high := (le_of_max_le_left v).trans u.high} r
  exact t _ _ _ {u with high := (le_of_max_le_right v).trans u.high} r

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.sign_threshold
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.label_threshold
