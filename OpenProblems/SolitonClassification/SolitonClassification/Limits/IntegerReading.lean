import SolitonClassification.Limits.CountScale

/-! # The nearest half-turn and the number of phase periods have a geometric meaning -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def miss (p : Profile) (u : ℝ) := |p.totalTurn u|-turns p u*π

def observedMass (p : Profile) (u : ℝ) := (waves p u:ℝ)/(turns p u*p.H)

def stressRatio (p : Profile) := √p.minimumStress

def Counted (p : Profile) (u : ℝ) : Prop :=
  ∃ g : p.slow.Chart, p.Runs g u (waves p u)

theorem counted {p : Profile} {u : ℝ} (b : p.SupportLap u) (g : p.slow.Chart) :
    Counted p u := by
  obtain ⟨k,i⟩ := p.runs b g
  exact ⟨g,(read_waves i).1.symm ▸ i⟩

theorem Counted.geometric {p : Profile} {u : ℝ} (g : Counted p u) :
    1≤waves p u ∧ ∀ Z, crossings p.c.k ⊆ Z → Z ⊆ {x|p.c.k x=0} → ∀ s,
      (Ico s (s+p.A*u) ∩ Z).Finite ∧ (Ico s (s+p.A*u) ∩ Z).ncard=2*waves p u := by
  obtain ⟨_,j⟩ := g
  exact ⟨j.positive,fun _ i h => j.anywhere i h⟩

theorem unique_turn {p : Profile} {u : ℝ} (h : |miss p u|<π/2) {n : ℤ}
    (i : |(|p.totalTurn u|)-(n:ℝ)*π|≤π/2) : n=(turns p u:ℤ) := by
  by_contra v
  have k : (n:ℝ)+1≤turns p u ∨ (turns p u:ℝ)+1≤n := by
    rcases lt_or_gt_of_ne v with a|a
    · exact Or.inl (by exact_mod_cast (show n+1≤(turns p u:ℤ) by omega))
    exact Or.inr (by exact_mod_cast (show (turns p u:ℤ)+1≤n by omega))
  unfold miss at h
  rcases k with a|a
  · linarith only [(abs_lt.mp h).1,(abs_le.mp i).2,mul_le_mul_of_nonneg_right a pi_pos.le]
  linarith only [(abs_lt.mp h).2,(abs_le.mp i).1,mul_le_mul_of_nonneg_right a pi_pos.le]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.counted
#print axioms ClosedSimilarity.Limits.Selected.Counted.geometric
#print axioms ClosedSimilarity.Limits.Selected.unique_turn
