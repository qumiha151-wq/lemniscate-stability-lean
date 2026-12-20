import SolitonClassification.Reflection.ExcludeShort

/-! # Embedded noncircular expanders at every sufficiently large allowed count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

theorem embedded {a : ℝ} {P : ℕ → Journey} (s : Sequence a P) :
    ∀ᶠ j in atTop, ∀ {n : ℕ} (h : RationalTurn (P j).turn 1 n),
      ∀ x : ℝ, InjOn ((P j).realize h).X (Ico x (x+((P j).realize h).c.period)) := by
  have d := _root_.half_pos (sq_pos_of_pos s.ratio.1)
  obtain ⟨C,k⟩ := embedded_unit_turn d
  filter_upwards [s.realizations C d] with j l n h
  obtain ⟨b,c,_,w⟩ := l h
  obtain ⟨_,_,_,v⟩ := ((P j).realize h).least_stress
  apply k _ b.le
  · intro x
    exact le_trans (by linarith [(abs_lt.mp w).1]) (v x)
  exact Or.inl (by rw [c.angle];simp)

theorem selected_expanders (B : ℝ) {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j : ℕ in atTop, ∃ p : Profile, B<p.H ∧ FirstReturn p j 1 2 ∧ ¬p.TwoRoots ∧
      |p.minimumStress-target^2|<ε ∧ (∀ x : ℝ, InjOn p.X (Ico x (x+p.c.period))) ∧
      (∀ s, (Ico s (s+p.c.period) ∩ crossings p.c.k).ncard=4*j) ∧
      ∃ L, p.SupportLap L ∧ (∀ v, p.SupportLap v → L≤v) ∧
        p.totalTurn L=π ∧ p.c.period=2*(p.A*L) := by
  obtain ⟨P,s,e⟩ := half_family
  filter_upwards [s.realizations B i,embedded s,e] with j l u h
  have r : RationalTurn (P j).turn 1 2 := by rw [h];exact half_turn
  obtain ⟨b,c,d,f⟩ := l r
  obtain ⟨L,w,y,v,t⟩ := c.least
  refine ⟨_,b,c,d,f,u r,fun x => ?_,L,w,v,?_,?_⟩
  · rw [c.counts];ring
  · rw [t.2.2.2];push_cast;ring
  simpa using y

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.selected_expanders
