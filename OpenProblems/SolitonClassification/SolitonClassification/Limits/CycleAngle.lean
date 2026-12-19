import SolitonClassification.Limits.AngleRigidity

/-! # Recognize the signed return using the shortest physical support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem shortest_of_runs {p : Profile} {g : p.slow.Chart} {v : ℝ} (a : p.Runs g v 1)
    {w : ℝ} (l : p.SupportLap w) : v≤w := by
  obtain ⟨k,b⟩ := p.runs l g
  have m : ((1:ℕ):ℝ)*p.slow.step≤(k:ℝ)*p.slow.step :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast b.positive) p.slow.step_pos.le
  have i := g.time.monotone (add_le_add_right m 0)
  rw [a.translate,b.translate] at i
  exact le_of_add_le_add_left i

theorem RealCycle.returns {p : Profile} {n : ℕ} {m : ℤ}
    (a : RealCycle p n m) {t : ℝ} (e : n*t=m*(2*π)) (i : 0<n)
    (g : p.slow.Chart) : Returns p t := by
  obtain ⟨u,l,_,k,b⟩ := a.support
  obtain ⟨s,h⟩ := (returns_iff p).mpr a.two
  obtain ⟨v,j,w⟩ := h.runs g
  have d := (shortest_of_runs j l).antisymm (k _ j.lap)
  subst v
  have o : s=t := w.symm.trans (mul_left_cancel₀ (by positivity : (n:ℝ)≠0) (b.trans e.symm))
  rwa [←o]

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.RealCycle.returns
