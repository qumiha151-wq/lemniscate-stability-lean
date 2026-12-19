import SolitonClassification.Limits.StressIntegrals

/-! # Physical bending, turning and zero counts on moving arcs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Profile
variable (p : Profile)

def normalizedCount (s t : ℝ) (Z : Set ℝ) :=
  ((p.zerosOn s t Z).ncard:ℝ)/p.H
def inflections (s t : ℝ) := p.normalizedCount s t (crossings p.c.k)
def distinct (s t : ℝ) := p.normalizedCount s t {x|p.c.k x=0}
def absolute (s t : ℝ) := p.arcTurning s t/p.H

end Profile

/-- Counts are normalized by maximum stress and use physical arclength. -/
structure ArcLimits (p : ℕ → Profile) (u v : ℕ → ℝ) (b : ℝ) : Prop where
  changes : Tendsto (fun n => (p n).inflections (u n) (v n)) atTop (𝓝 b)
  zeros : Tendsto (fun n => (p n).distinct (u n) (v n)) atTop (𝓝 b)
  absolute : Tendsto (fun n => (p n).absolute (u n) (v n)) atTop (𝓝 (π*b))

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem count_limit {u v : ℕ → ℝ} {s t : ℝ} (i : Tendsto u atTop (𝓝 s))
    (j : Tendsto v atTop (𝓝 t)) (l : ∀ᶠ n in atTop, u n≤v n)
    (Z : ℕ → Set ℝ) (g : ∀ n, crossings (p n).c.k ⊆ Z n)
    (h : ∀ n, Z n ⊆ {x|(p n).c.k x=0}) :
    Tendsto (fun n => (p n).normalizedCount (u n) (v n) (Z n)) atTop
      (𝓝 (frequency W s t)) := by
  obtain ⟨C,_,d⟩ := arc_estimates
  apply tendsto_of_vanishing_error (a.frequency_limit i j)
    (a.vanish_error i j C (by decide : (1:ℕ)≠0))
  filter_upwards [l,a.high.eventually (eventually_ge_atTop 1)] with n k m
  rw [pow_one]
  exact ((d _ m _ _ k).count (Z n) (g n) (h n)).2

theorem measured {u v : ℕ → ℝ} {s t : ℝ} (i : Tendsto u atTop (𝓝 s))
    (j : Tendsto v atTop (𝓝 t)) (l : ∀ᶠ n in atTop, u n≤v n) :
    ArcLimits p u v (frequency W s t) := by
  refine ⟨a.count_limit i j l (fun n => crossings (p n).c.k)
    (fun _ => Subset.rfl) (fun _ _ h => h.1),
    a.count_limit i j l (fun n => {x|(p n).c.k x=0})
    (fun _ _ h => h.1) (fun _ => Subset.rfl),?_⟩
  obtain ⟨C,_,d⟩ := arc_estimates
  apply tendsto_of_vanishing_error ((a.frequency_limit i j).const_mul π)
    (a.vanish_error i j C (by decide : (1:ℕ)≠0))
  filter_upwards [l,a.high.eventually (eventually_ge_atTop 1)] with n k m
  rw [pow_one]
  exact (d _ m _ _ k).turning

theorem bending_limit {u v : ℕ → ℝ} {s t : ℝ} (i : Tendsto u atTop (𝓝 s))
    (j : Tendsto v atTop (𝓝 t)) (l : ∀ᶠ n in atTop, u n≤v n) :
    Tendsto (fun n => (p n).arcBending (u n) (v n)/(p n).A^3) atTop
      (𝓝 (γ*(∫ x in s..t, ‖W x‖))) := by
  obtain ⟨C,_,d⟩ := arc_estimates
  apply tendsto_of_vanishing_error ((a.stress_limit i j).const_mul γ)
    (a.vanish_error i j C (by decide : (2:ℕ)≠0))
  filter_upwards [l,a.high.eventually (eventually_ge_atTop 1)] with n k m
  exact (d _ m _ _ k).bending

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.measured
#print axioms ClosedSimilarity.Limits.Convergence.bending_limit
