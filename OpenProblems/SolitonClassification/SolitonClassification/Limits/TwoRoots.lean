import SolitonClassification.Limits.GlobalState

/-! # One fast oscillation is exactly the two-inflection support exception -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Profile

def TwoRoots (p : Profile) := ∃ u, p.SupportLap u ∧
    (p.zerosOn 0 u (crossings p.c.k)).ncard=2

theorem single_iff (p : Profile) (a : p.slow.Chart) :
    Function.Periodic (Phased.path p a) p.slow.step ↔ p.TwoRoots := by
  rw [Phased.one_cycle]
  constructor
  · rintro ⟨u,j⟩
    exact ⟨u,j.lap,by simpa only [zero_add,mul_one] using
      (j.counted Subset.rfl (fun _ h => h.1) 0).2⟩
  rintro ⟨u,i,b⟩
  obtain ⟨k,m⟩ := p.runs i a
  have g := (m.counted Subset.rfl (fun _ h => h.1) 0).2
  rw [zero_add,b] at g
  have r : k=1 := by omega
  subst k
  exact ⟨u,m⟩

theorem multiple {p : Profile} {u : ℝ} {a : p.slow.Chart} {k : ℕ}
    (m : p.Runs a u k) (i : ¬p.TwoRoots) :
    Phased.Multiple p.slow.rate (Phased.path p a) k :=
  ⟨Phased.actual _ _,m.positive,Phased.path_period _ _ m,fun h => i ((p.single_iff a).mp h)⟩

theorem Runs.phase_length {p : Profile} {u : ℝ} {a : p.slow.Chart} {k : ℕ}
    (m : p.Runs a u k) :
    Phased.span p.slow.rate k=(Limits.cycle/√2)*p.inflections 0 u := by
  have r := m.changes 0
  rw [zero_add] at r
  have b := p.Hp
  rw [Phased.span,Phased.tick,p.rate_eq,r]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.single_iff
#print axioms ClosedSimilarity.Limits.Profile.Runs.phase_length
