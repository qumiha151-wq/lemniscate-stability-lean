import SolitonClassification.MomentStress

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def swing {A : Type*} [CommRing A] (M : A) := (1+16*M^2)*M

namespace Marked
variable {m : Marked} {M : ℝ}

theorem along_swing (h : m.Anchored) (hl : m.curve.period≤M) (s t : ℝ) :
    |m.along s-m.along t|≤swing M := by
  have g := m.curve.period_pos
  have p : Function.Periodic (fun r => m.budget r+m.along r) m.curve.period :=
    fun r => by simp only [m.budget_period r,m.along_period r]
  have q : Function.Periodic (fun r => m.budget r-m.along r) m.curve.period :=
    fun r => by simp only [m.budget_period r,m.along_period r]
  have K : 0≤1+16*M^2 := by positivity
  have a := cycle_drop g p
    (fun r => (budget_rate h r).add (m.along_rate r)) K
    (fun r => by
      rw [h.scale]
      nlinarith only [budget_lower h hl r,sq_nonneg (m.curve.k r + m.across r),sq_nonneg (m.curve.k r),sq_nonneg (m.across r)])
  have b := cycle_drop g q
    (fun r => (budget_rate h r).sub (m.along_rate r)) K
    (fun r => by
      rw [h.scale]
      nlinarith only [budget_lower h hl r,sq_nonneg (m.curve.k r - m.across r),sq_nonneg (m.curve.k r),sq_nonneg (m.across r)])
  rw [abs_le,swing]
  constructor
  · linarith only [a t s,b s t,mul_le_mul_of_nonneg_left hl K]
  · linarith only [a s t,b t s,mul_le_mul_of_nonneg_left hl K]

theorem bend_lower (h : m.Anchored) : ∃ t, 1≤|m.curve.k t| := by
  have p : Function.Periodic
      (fun r => m.along r + m.curve.k r*m.curve.v r) m.curve.period :=
    fun r => by simp only [m.along_period r,m.curve.periodic_k r,m.curve.periodic_v r]
  obtain ⟨t,u⟩ := cycle_zero m.curve.period_pos p
    (fun r => (m.along_rate r).add (m.kv_rate r))
  rw [h.scale,loadSq] at u
  refine ⟨t,?_⟩
  by_contra! b
  have d := pow_lt_pow_left₀ b (abs_nonneg _) (by decide : (4:ℕ)≠0)
  rw [one_pow,←abs_pow,abs_of_nonneg (by positivity : 0 ≤ m.curve.k t^4)] at d
  linarith only [u,d,sq_nonneg (m.curve.v t)]

theorem bend_zero (n : ¬m.FlatBend) : ∃ t, m.curve.k t=0 := by
  obtain ⟨z,r⟩ := m.curve.exists_centered_profile_with_curvature m.dil m.rot m.vx m.vy m.fits
  have e : ¬ ((∀ s, 0≤m.curve.k s) ∨ (∀ s, m.curve.k s≤0)) := by
    intro d
    obtain ⟨c,_,_,k,_⟩ := z.one_sign_centered_circle_of_period m.curve.period_pos (by rwa [r])
    rw [r] at k
    exact n (fun t => (k t).trans (k 0).symm)
  push Not at e
  obtain ⟨⟨a,l⟩,⟨b,u⟩⟩ := e
  obtain ⟨t,w⟩ := intermediate_value_univ a b m.curve.continuous_k
    (show 0∈Icc (m.curve.k a) (m.curve.k b) from ⟨l.le,u.le⟩)
  exact ⟨t,w⟩

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.along_swing
#print axioms ClosedSimilarity.ShapeMoments.Marked.bend_lower
#print axioms ClosedSimilarity.ShapeMoments.Marked.bend_zero
