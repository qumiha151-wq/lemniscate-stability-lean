import SolitonClassification.Reflection.SelectedEmbedding

/-! # Two primitive closed expanders with equal counts and unequal stress ratios -/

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

theorem twins {d : ℝ} (i : d∈Ioo bottom edge) :
    ∃ a b : ℝ, a∈Ioo (0:ℝ) 1 ∧ b∈Ioo (0:ℝ) 1 ∧ a≠b ∧ angle a=d ∧ angle b=d ∧
      ∀ B : ℝ, ∀ ε : ℝ, 0<ε → ∀ᶠ j : ℕ in atTop, ∃ p q : Profile,
        B<p.H ∧ B<q.H ∧ FirstReturn p j (turns d j) (copies d j) ∧
        FirstReturn q j (turns d j) (copies d j) ∧ ¬p.TwoRoots ∧ ¬q.TwoRoots ∧
        |p.minimumStress-a^2|<ε ∧ |q.minimumStress-b^2|<ε ∧
        p.minimumStress≠q.minimumStress := by
  have k := i.2.trans window.2
  obtain ⟨a,b,l,m,n,f,g,y,z⟩ := two_levels i
  obtain ⟨_,_,_,p⟩ := realize (T:=rationalData k) l y.ne' f
  obtain ⟨_,_,_,q⟩ := realize (T:=rationalData k) m z.ne g
  obtain ⟨P,s,r⟩ := p.sequence
  obtain ⟨Q,t,u⟩ := q.sequence
  refine ⟨a,b,l,m,n,f,g,fun B ε w => ?_⟩
  have v : a^2≠b^2 := fun e => n ((sq_eq_sq₀ l.1.le m.1.le).mp e)
  have e := abs_pos.mpr (sub_ne_zero.mpr v)
  let δ := min ε (|a^2-b^2|/2)
  have pos : 0<δ := lt_min w (_root_.half_pos e)
  filter_upwards [r,u,odd_turn k p,odd_turn k q,s.realizations B pos,t.realizations B pos]
    with j a1 a2 b1 b2 p1 p2
  rw [←a1] at b1
  rw [←a2] at b2
  obtain ⟨A,C,E,G⟩ := p1 b1
  obtain ⟨D,F,H,I⟩ := p2 b2
  refine ⟨_,_,A,D,C,F,E,H,G.trans_le (min_le_left _ _),I.trans_le (min_le_left _ _),?_⟩
  intro eq
  rw [eq] at G
  have h := min_le_right ε (|a^2-b^2|/2)
  change δ≤_ at h
  obtain ⟨x1,x2⟩ := abs_lt.mp G
  obtain ⟨x3,x4⟩ := abs_lt.mp I
  rcases le_total 0 (a^2-b^2) with r1|r1
  · rw [abs_of_nonneg r1] at h;linarith
  rw [abs_of_nonpos r1] at h;linarith

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.twins
