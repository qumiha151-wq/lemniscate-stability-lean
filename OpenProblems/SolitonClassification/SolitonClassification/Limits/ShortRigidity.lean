import SolitonClassification.Limits.RotateCurve
import SolitonClassification.Limits.MixedSupport

/-! # Signed one-cycle rigidity stated directly on physical immersed curves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem short_sign :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots → ∀ x, 0<p.across 0*p.across x := by
  apply by_large_sequence
  intro p h f
  push Not at f
  choose t l using fun n => (f n).2
  obtain ⟨φ,_,Y,W,a⟩ := Profile.compact h
  obtain ⟨q,j,m⟩ := a.near_circle (fun n => (f _).1)
  have C : Continuous Phased.Y := by unfold Phased.Y;fun_prop
  have i := (C.tendsto _).comp (m.sample tendsto_id (fun _ => 0))
  have k := (C.tendsto _).comp (m.sample tendsto_id (t ∘ φ))
  have v : q*q≤0 := le_of_tendsto (i.mul k) (Eventually.of_forall fun n => l (φ n))
  nlinarith [γ_pos]

theorem short_rigidity :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots →
      p.a=1 ∧ p.b=0 ∧ (∀ x, 0<p.across 0*p.across x) ∧
      ∀ q : Profile, q.TwoRoots → p.H=q.H → 0≤p.across 0*q.across 0 →
        ∃ ρ : ℂ, ‖ρ‖=1 ∧ ∃ s : ℝ, ∀ u : ℝ,
          p.X (u+s)=ρ*q.X u ∧ p.T (u+s)=ρ*q.T u ∧ p.c.k (u+s)=q.c.k u := by
  obtain ⟨C,i⟩ := short_reversal
  obtain ⟨D,j⟩ := single_profile
  obtain ⟨E,k⟩ := short_sign
  refine ⟨max C (max D E),fun p h v => ?_⟩
  obtain ⟨a,b,c⟩ := (show C≤p.H ∧ D≤p.H ∧ E≤p.H by simpa only [max_le_iff] using h)
  obtain ⟨⟨g⟩,m⟩ := i p a v
  have n : p.b=0 := (Phased.pitch_zero (m g)).1
  refine ⟨Profile.pure_unit n,n,k p c v,fun q w e z => ?_⟩
  obtain ⟨r⟩ := (i q (a.trans_eq e) w).1
  have l : Phased.Agreement g r := ⟨e,j p b v q w e z g r⟩
  exact l.congruent

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.short_sign
#print axioms ClosedSimilarity.Limits.short_rigidity
