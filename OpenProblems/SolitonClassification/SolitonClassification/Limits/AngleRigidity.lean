import SolitonClassification.Limits.MatchedPeak

/-! # A real signed return angle determines the high-stress shape -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

def SameCurve (p p' : Profile) : Prop :=
  ∃ ρ : ℂ, ‖ρ‖=1 ∧ ∃ s : ℝ, ∀ u : ℝ,
    p.X (u+s)=ρ*p'.X u ∧ p.T (u+s)=ρ*p'.T u ∧ p.c.k (u+s)=p'.c.k u

theorem signed_product {a b q : ℝ} (h : q^2=3*γ)
    (i : 0≤a*q) (k : 0≤b*q) : 0≤a*b := by
  have u : 0<q^2 := by rw [h];exact mul_pos (by norm_num) γ_pos
  exact nonneg_of_mul_nonneg_left (by
    rw [show a*b*q^2=a*q*(b*q) by ring];exact mul_nonneg i k) u

theorem angle_rigidity :
    ∃ R, ∀ p p' : Profile, R≤p.H → R≤p'.H → ∀ t, Returns p t → Returns p' t →
      t≠0 ∧ p.H=p'.H ∧ SameCurve p p' := by
  obtain ⟨⟨f⟩,⟨g⟩⟩ := two_signs
  obtain ⟨R,i⟩ := covers_both f g
  obtain ⟨S,j⟩ := short_rigidity
  refine ⟨max R S,fun p p' a b t h k => ?_⟩
  have y := (returns_iff p).mp ⟨_,h⟩
  have z := (returns_iff p').mp ⟨_,k⟩
  have w := (j p (le_of_max_le_right a) y).2.2.2 p' z
  rcases i p (le_of_max_le_left a) t h with ⟨u,d,v⟩|⟨u,d,v⟩ <;>
    rcases i p' (le_of_max_le_left b) t k with ⟨u',d',v'⟩|⟨u',d',v'⟩
  · have e := f.same_peak v v' h k
    exact ⟨left_ne_zero_of_mul u.ne,e,w e (signed_product f.root d d')⟩
  · exact ((u.trans u').false).elim
  · exact ((u'.trans u).false).elim
  have e := g.same_peak v v' h k
  exact ⟨left_ne_zero_of_mul u.ne',e,w e (signed_product g.root
    (by rw [mul_neg];linarith) (by rw [mul_neg];linarith))⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.angle_rigidity
