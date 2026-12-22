import Migration.Carrier.Evolution.FrozenAgreement

/-! # Endpoint conditions, inactive translations and persistence of the projected subspace -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
namespace Frozen
variable {ξ : ℝ} {j k : ℕ} (D : JacobiBasis ξ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a b : ℝ} {S : Scale a b E}
variable [CompleteSpace E]
variable {A B d σ δ : ℝ} {c : ℝ × ℝ → ℝ} {M : ℤ → ℝ}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
  {ρ : ℝ} {f : ℤ → ℤ → E}

def Boundary (y : ℤ → ℤ → Paths a b) (l : a ≤ b) :=
  ∀ n i, analyze ξ D.F (y n) i ⟨start (D.μ i) a b,start_in (D.μ i) l⟩ = 0 ∧
    (D.μ i = 0 → analyze ξ D.F (y n) i = 0)

theorem boundary (R : Scale a b E) (p : |ξ| ≤ 1) (s : Mixed wt k wt j f) :
    Boundary D (solution D h g R f) g.le ∧
    project D (solution D h g R f) = solution D h g R f := by
  obtain ⟨_,_,u⟩ := h.uniform (I := D.I) k
  have a := (resolve_bound D p s).1
  have t := (u g D.μ).cont R (fun i => eig_pos (D.μ i)) a
  have q (n) : analyze ξ D.F (solution D h g R f n) = h.traj g R D.μ (resolve D f) n :=
    D.analyze_synth p (t.row n)
  have e (n) (i : D.I) (v : D.μ i = 0) : h.traj g R D.μ (resolve D f) n i = 0 := by
    rw [Rate.traj,resolve_zero D f v,(h.channel_null R g (D.μ i)).1,Pi.zero_apply]
  constructor
  · intro n i
    rw [q]
    exact ⟨(h.evolution g R a n i).2.2,e n i⟩
  have l : resolve D (solution D h g R f) = h.traj g R D.μ (resolve D f) := by
    funext n i
    rw [resolve,q,mask]
    split
    · exact (e n i ‹_›).symm
    rfl
  rw [project,l]
  rfl

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.boundary
