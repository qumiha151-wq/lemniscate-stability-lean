import Migration.Carrier.Evolution.TransformLinear

/-! # Linearity of the Fourier solution and derivative -/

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

theorem linear (R : Scale a b E) (p : |ξ| ≤ 1) {v : ℤ → ℤ → E}
    (s : Mixed wt k wt j f) (t : Mixed wt k wt j v) (z : ℂ) :
    solution D h g R (z • f + v) = z • solution D h g R f + solution D h g R v ∧
    derivative D h g R (z • f + v) = z • derivative D h g R f + derivative D h g R v := by
  obtain ⟨_,_,u⟩ := h.uniform (I := D.I) k
  have b := u g D.μ
  have a := (resolve_bound D p s).1
  have y := (resolve_bound D p t).1
  have q (i) : 0 < (eig ∘ D.μ) i := eig_pos _
  obtain ⟨d,r⟩ := h.family_linear g R a y z
  unfold solution derivative
  rw [resolve_linear D p s t,d,r]
  exact ⟨restore_linear D p (b.cont R q a) (b.cont R q y) z,
    restore_linear D p (b.speed R q a).1 (b.speed R q y).1 z⟩

theorem resolve_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : |ξ| ≤ 1)
    (s : Mixed wt k wt j f) (L : E →L[ℂ] F) :
    resolve D (fun n => L ∘ f n) = fun n => L ∘ resolve D f n := by
  funext n i
  simp only [resolve,mask,Function.comp_apply]
  split
  · exact (map_zero _).symm
  apply HasSum.tsum_eq
  apply (L.hasSum ((D.system.analysis p (s.row n)).1 i).hasSum).congr_fun
  exact fun _ => (map_smul L _ _).symm

end Frozen

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Frozen.linear
#print axioms MigrationGeometry.Carrier.Evolution.Frozen.resolve_map
