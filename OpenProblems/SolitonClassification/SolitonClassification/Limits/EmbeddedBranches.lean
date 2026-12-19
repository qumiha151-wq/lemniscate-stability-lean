import SolitonClassification.Limits.ManyRoots

/-! # Embedded pure dilations with either orientation and exactly any sufficiently large even number of inflections -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem embedded_many (R : ℝ) {m : ℤ} (h : m=1 ∨ m= -1) {δ : ℝ} (d : δ<1) :
    ∀ᶠ n : ℕ in atTop, ∃ p : Profile,
      R<p.H ∧ δ<p.minimumStress ∧ RealCycle p n m ∧
        ∀ s : ℝ, InjOn p.X (Ico s (s+p.c.period)) := by
  obtain ⟨C,k⟩ := embedded_unit_turn (by norm_num : (0:ℝ)<1/2)
  have i : m≠0 := by omega
  filter_upwards [many_roots (max R C) i (max_lt d (by norm_num : (1:ℝ)/2<1))] with n a
  have j : IsCoprime (n:ℤ) m := by
    refine ⟨0,m,?_⟩
    rcases h with rfl|rfl <;> norm_num
  obtain ⟨p,b,v,z⟩ := a j
  obtain ⟨_,_,_,u⟩ := p.least_stress
  refine ⟨p,(le_max_left _ _).trans_lt b,(le_max_left _ _).trans_lt v,z,
    k p ((le_max_right _ _).trans b.le) (fun x =>
      (le_max_right _ _).trans (v.le.trans (u x))) ?_⟩
  rw [z.angle]
  rcases h with rfl|rfl <;> simp

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.embedded_many
