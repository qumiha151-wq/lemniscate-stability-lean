import SolitonClassification.Limits.CoverRotation

/-! # Complete signed classification of high-stress curves with a two-inflection support return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem all_short_curves (B : ℝ) :
    ∃ R : ℝ, B≤R ∧ ∀ p : Profile, R≤p.H → p.TwoRoots →
      ∃ (q : ℚ) (b : Profile) (d : ℕ), q≠0 ∧ 0<d ∧ Returns p (q*(2*π)) ∧
        RealCycle b q.den q.num ∧ SameCurve b p ∧ b.H=p.H ∧
        p.c.period=d*b.c.period ∧ p.rotation=d*(q.num*(2*π)) ∧
        ∀ s, (Ico s (s+p.c.period) ∩ crossings p.c.k).ncard=2*(d*q.den) := by
  obtain ⟨R,δ,j,a,k⟩ := unique_rational B
  obtain ⟨S,h⟩ := rational_converse a
  refine ⟨max R S,j.trans (le_max_left _ _),fun p v l => ?_⟩
  obtain ⟨t,n,m,w,z,u,i,e,g,c⟩ := h _ (le_of_max_le_right v) l
  obtain ⟨q,b,o,_⟩ := reduce_angle i e
  obtain ⟨r,_,y,_,f⟩ := k _ _ _ z u q.den_pos q.isCoprime_num_den.symm o
  obtain ⟨s,x⟩ := f p (le_of_max_le_left v) w
  obtain ⟨d,pd,D,E⟩ := x.cover y
  have N : n=d*q.den := by
    have h' : (n:ℝ)=d*(q.den:ℝ) := by
      apply mul_right_cancel₀ z
      rw [mul_assoc,o,e,←g,E]
    exact_mod_cast h'
  have nz : q≠0 := by intro m;rw [m,Rat.cast_zero,zero_mul] at b;exact z b
  refine ⟨q,r,d,nz,pd,b ▸ w,y,x,s,D,E,fun t => ?_⟩
  rw [c,N]

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.all_short_curves
