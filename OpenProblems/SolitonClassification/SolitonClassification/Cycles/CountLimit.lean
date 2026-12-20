import SolitonClassification.Cycles.ManyWaves

/-! # Uniformity in profiles and count at a single fixed stress cutoff -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
theorem fit_by_count {δ : ℝ} (d : 0<δ) {N : ℕ} (i : 0<N) :
    ∃ R, ∀ ε : ℝ, 0<ε → ∀ᶠ M in atTop, ∀ p : Profile, R≤p.H → δ≤p.minimumStress →
      Mirror.Counted N M p → ∀ r, Selects r p → Fit r ε N p := by
  obtain ⟨R,b⟩ := many_waves d i
  refine ⟨R,fun ε j => ?_⟩
  obtain ⟨S,c⟩ := joint_fit d j i
  filter_upwards [b S] with M v p x y w
  exact c p (v p x y w) y w.winding

theorem Fit.count_estimate {p : Profile} {N M : ℕ} {r ε : ℝ}
    (s : Fit r ε N p) (h : Mirror.Counted N M p) :
    |2*M/p.H-2*N*(1+r^2)*kappaStar|<ε := by
  rw [←actual_count h]
  exact s.density

theorem Fit.apply_member {B δ ε : ℝ} {N M : ℕ}
    {p q r : Profile} (t : Triple B δ ε N M p q r)
    (v : ∀ a : Profile, B≤a.H → δ≤a.minimumStress →
      Mirror.Counted N M a → ∀ u, Selects u a → Fit u ε N a) :
    Fit 1 ε N p ∧ Fit target ε N q ∧ Fit target ε N r :=
  ⟨v _ t.first.high t.first.stress t.first.toCounted 1 (.inl ⟨t.short,rfl⟩),
   v _ t.second.high t.second.stress t.second.toCounted target (.inr ⟨t.nonshort.1,rfl⟩),
   v _ t.third.high t.third.stress t.third.toCounted target (.inr ⟨t.nonshort.2,rfl⟩)⟩

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.fit_by_count
