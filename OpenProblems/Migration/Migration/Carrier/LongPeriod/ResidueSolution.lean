import Migration.Carrier.LongPeriod.LongRestriction

/-! # Solve one input residue with all generated slow frequencies retained -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
variable (D : JacobiBasis (waveNo N r))
  [CompleteSpace E] {f : ℤ → E} {C L H : ℝ}

def field (R : Scale a b E) (f : ℤ → E) :=
  fold N r (Frozen.solution D h g R (lift f))

def speed (R : Scale a b E) (f : ℤ → E) :=
  fold N r (Frozen.derivative D h g R (lift f))

theorem continuous_cell (R : Scale a b E) (u : |waveNo N r| ≤ 1)
    {x : ℤ → ℤ → E} (s : Mixed wt k wt j x) :
    Mixed wt k wt j (Frozen.solution D h g R x) := by
  obtain ⟨_,_,v⟩ := h.uniform (I := D.I) k
  have z := (v g D.μ).cont R (fun i => eig_pos (D.μ i)) (Frozen.resolve_bound D u s).1
  exact (Frozen.restore_bound D u z).1

theorem residue (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (o : 0 < ‖Frequency.phase (waveNo N r) - 1‖)
    (b : orderNorm wt j (h.multiplier g) ≤ C) (s : OrderSum wt j f)
    (v : Frozen.Result D h g T (j+4) j L (lift f)) :
    Approx h g T N j (coset N r f) (field h g D S f) (speed h g D S f)
      (2^(j+4) * L * orderNorm wt j f) ((N:ℝ)⁻¹ * (factor j C * L) * orderNorm wt j f) := by
  obtain ⟨l,t⟩ := lift_bound s (j+4)
  have w := restrict h g T p u (Frozen.separated D h g T u o l) l v.temporal
    (continuous_cell h g D S u l) v.spatial v.bound b
  rw [t,← mul_assoc,← mul_assoc,mul_assoc (N:ℝ)⁻¹] at w
  exact w

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.residue
#print axioms MigrationGeometry.Carrier.LongPeriod.continuous_cell
