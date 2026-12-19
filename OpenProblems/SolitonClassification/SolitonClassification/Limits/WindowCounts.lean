import SolitonClassification.Limits.PeriodicCrossings

/-! # Both normalized counts dominate all shorter arcs at any starting point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem subcount {s t x u : ℝ} {Z : Set ℝ} (h : 1≤p.H) (j : p.SupportLap u)
    (b : t≤s+u) (f : crossings p.c.k ⊆ Z) (g : Z ⊆ {x | p.c.k x=0})
    (v : Function.Periodic Z (p.A*u)) :
    p.normalizedCount s t Z≤p.normalizedCount x (x+u) Z := by
  obtain ⟨_,_,a⟩ := arc_estimates
  have r := ((a p h x (x+u) (le_add_of_nonneg_right j.positive.le)).count Z f g).1
  rw [zerosOn,p.arc_shift] at r
  have l := p.arcAt_strict.monotone b
  rw [p.arc_shift] at l
  rw [normalizedCount,normalizedCount,zerosOn,zerosOn,p.arc_shift]
  apply div_le_div_of_nonneg_right _ p.Hp.le
  exact_mod_cast window_subset (mul_pos p.Ap j.positive) v l _ r

theorem subinflections {s t u : ℝ} (h : 1≤p.H) (j : p.SupportLap u)
    (b : t≤s+u) (x : ℝ) : p.inflections s t≤p.inflections x (x+u) :=
  p.subcount h j b Subset.rfl (fun _ h => h.1) (crossing_period j.k)

theorem subzeros {s t u : ℝ} (h : 1≤p.H) (j : p.SupportLap u)
    (b : t≤s+u) (x : ℝ) : p.distinct s t≤p.distinct x (x+u) :=
  p.subcount h j b (fun _ h => h.1) Subset.rfl (j.k.comp (fun k => k=0))

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.subinflections
#print axioms ClosedSimilarity.Limits.Profile.subzeros
