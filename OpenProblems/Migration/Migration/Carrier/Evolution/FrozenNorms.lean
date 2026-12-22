import Migration.Carrier.Evolution.FrozenData

/-! # The three estimates of (10.8) in the original coefficient norms -/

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
  {h : Rate c A B d} (g : Clock A B a b σ) (R : Scale a b E)
  {ρ : ℝ} {f : ℤ → ℤ → E}
namespace Constants
variable (K : Constants h ρ k)

theorem integral {f : ℤ → ℤ → Data a b} (p : |ξ| ≤ 1) (s : Mixed wt k wt j f) :
    Mixed wt k wt j (solution D h g (massScale a b) f) ∧
      mixedNorm wt k wt j (solution D h g (massScale a b) f) ≤
        K.trace j * mixedNorm wt k wt j f :=
  through_bound D p s K.major.nonneg
    ((K.family D g).path (fun i => eig_pos (D.μ i)) (resolve_bound D p s).1)

theorem time (p : |ξ| ≤ 1) (s : Mixed wt k wt j f) :
    Mixed wt k wt j (derivative D h g R f) ∧
      mixedNorm wt k wt j (derivative D h g R f) ≤ K.first j * mixedNorm wt k wt j f :=
  through_bound D p s
    (add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr h.pos.le) K.major.nonneg))
    ((K.family D g).speed R (fun i => eig_pos (D.μ i)) (resolve_bound D p s).1)

theorem space (p : |ξ| ≤ 1) (a : Allowed ρ ξ) (s : Mixed wt k wt j f) :
    Mixed wt k wt (j+4) (pathValue R (solution D h g R f)) ∧
      mixedNorm wt k wt (j+4) (pathValue R (solution D h g R f)) ≤
        K.fourth j * mixedNorm wt k wt j f := by
  have v := (resolve_bound D p s).1
  have l := K.family D g
  rw [solution,restore_value D p (l.cont R (fun i => eig_pos (D.μ i)) v)]
  exact through_bound D p s
    (mul_nonneg (zero_le_one.trans (cost4_one h.pos K.positive)) K.major.nonneg)
    (l.gain R K.positive (active D K.gap a f) v)

end Constants
end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.Constants.time
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.Constants.space
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.Constants.integral
