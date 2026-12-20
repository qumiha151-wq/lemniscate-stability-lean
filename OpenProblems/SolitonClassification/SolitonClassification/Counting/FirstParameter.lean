import SolitonClassification.Counting.HalfOpenLattice

/-! # Every physical parameter has a unique half-cell index and phase -/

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

theorem span_pos : 0<span := by rw [span_eq];linarith [crest_positive]

def cellPhase (j : ℕ) (x : ℝ) := crest+j*span+(x+crest)

theorem cell_phase {x : ℝ} (h : x∈cell) (j : ℕ) :
    cellPhase j x∈Ico (crest+j*span) (crest+j*span+span) := by
  unfold cellPhase
  constructor
  · linarith [h.1]
  · linarith [h.2,span_eq]

theorem twice_span (M : ℕ) : (↑(2*M:ℕ):ℝ)*span=waves M := by
  unfold span waves
  push_cast
  ring

variable {p : Profile} (g : p.slow.Chart)

def firstParam (d : ℝ) (j : ℕ) (x : ℝ) :=
  parameter g (arcTime p (rowStart p d j) span) x

theorem first_param (d : ℝ) (j : ℕ) (x : ℝ) :
    firstParam g d j x=parameter g d (cellPhase j x) := by
  unfold firstParam parameter lengthPoint rowStart arcTime cellPhase
  simp only [time_add]
  rw [span_eq,time_mul]
  simp only [windowTime]
  congr 2
  ring

variable {M : ℕ} (v : p.Runs g p.length M)
include v

theorem first_cover (d : ℝ) {z : ℝ} (h : z∈domain p) :
    ∃ j : Fin (2*M), ∃ x∈cell, firstParam g d j x=z := by
  obtain ⟨u,a,b⟩ := (parameter_chart g v d crest).surjOn h
  rw [←twice_span M] at a
  obtain ⟨j,e⟩ := divide_period span_pos a
  refine ⟨j,u-(crest+(j:ℕ)*span)-crest,⟨by linarith [e.1],by linarith [e.2,span_eq]⟩,?_⟩
  rw [first_param,cellPhase]
  convert b using 2
  ring

theorem first_unique (d : ℝ) {j k : Fin (2*M)} {x y : ℝ} (a : x∈cell) (b : y∈cell)
    (h : firstParam g d j x=firstParam g d k y) : j=k ∧ x=y := by
  have i := cell_phase a j
  have w := cell_phase b k
  have m := (parameter_chart g v d crest).injOn
  rw [←twice_span M] at m
  rw [first_param,first_param] at h
  have q := m (lattice_subset j crest span_pos i) (lattice_subset k crest span_pos w) h
  have o := lattice_index (i:=j) (j:=k) span_pos i (q.symm ▸ w)
  subst k
  exact ⟨rfl,by unfold cellPhase at q;linarith⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.first_param
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.first_cover
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.first_unique
