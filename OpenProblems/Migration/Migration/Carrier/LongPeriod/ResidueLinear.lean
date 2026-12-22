import Migration.Carrier.LongPeriod.ResidueTrace

/-! # The unrestricted and folded solution maps preserve superposition -/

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

theorem derivative_cell (R : Scale a b E) (u : |waveNo N r| ≤ 1)
    {x : ℤ → ℤ → E} (s : Mixed wt k wt j x) :
    Mixed wt k wt j (Frozen.derivative D h g R x) := by
  obtain ⟨_,_,v⟩ := h.uniform (I := D.I) k
  have z := ((v g D.μ).speed R (fun i => eig_pos (D.μ i)) (Frozen.resolve_bound D u s).1).1
  exact (Frozen.restore_bound D u z).1

def Linear (R : Scale a b E) (j : ℕ) :=
  ∀ {f v : ℤ → E}, OrderSum wt j f → OrderSum wt j v → ∀ z : ℂ,
    field h g D R (z • f + v) = z • field h g D R f + field h g D R v ∧
    speed h g D R (z • f + v) = z • speed h g D R f + speed h g D R v

theorem residue_linear (R : Scale a b E) (u : |waveNo N r| ≤ 1) (j : ℕ) :
    Linear h g D R j := by
  intro f v s t z
  have l := (lift_bound s 0).1
  have m := (lift_bound t 0).1
  obtain ⟨d,e⟩ := Frozen.linear D h g R u l m z
  unfold field speed
  rw [lift_linear,d,e]
  exact ⟨line_linear N r (continuous_cell h g D R u l) (continuous_cell h g D R u m) z,
    line_linear N r (derivative_cell h g D R u l) (derivative_cell h g D R u m) z⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.residue_linear
#print axioms MigrationGeometry.Carrier.LongPeriod.derivative_cell
