import Migration.Carrier.TwoModes.PhysicalResponse

/-! # The two discarded translation channels in physical time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TwoModes

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable (D : JacobiBasis 0) (R : Samples)

theorem Solves.weaken {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Scale a b E} {V : Times S} {g : Dilation A B a b σ}
    {f : DataSum E} {y : Slot → Paths a b} {z : Slot → E} {M : ℝ}
    (r : Solves g V H f y z K) (e : K ≤ M) : Solves g V H f y z M :=
  {r with bound := r.bound.trans e}

structure Joint (j : ℕ) (C : ℝ) : Prop where
  sup : ∀ {u : ℤ → ℤ → Paths a b}, Mixed wt 0 wt j u →
    Solves g (supTimes a b) H (R.input D u) (cy g L G (R.input D u)) (cz g L G (R.input D u))
      (C * mixedNorm wt 0 wt j u)
  mass : ∀ {u : ℤ → ℤ → Data a b}, Mixed wt 0 wt j u →
    Solves g (massTimes a b) H (R.input D u) (my g L G (R.input D u)) (mz g L G (R.input D u))
      (C * mixedNorm wt 0 wt j u)
  point : ∀ {u : ℤ → ℤ → Data a b}, Mixed wt 0 wt j u →
    OrderSum size 0 (fun i => (σ:ℂ)⁻¹ • my g L G (R.input D u) i) ∧
    orderNorm size 0 (fun i => (σ:ℂ)⁻¹ • my g L G (R.input D u) i) ≤
      C * mixedNorm wt 0 wt j u
  agree : ∀ {u : ℤ → ℤ → Paths a b}, Mixed wt 0 wt j u →
    my g L G (R.input D (fun m => incl a b ∘ u m)) = cy g L G (R.input D u) ∧
    mz g L G (R.input D (fun m => incl a b ∘ u m)) = incl a b ∘ cz g L G (R.input D u)

theorem joint (h : 0 ≤ K) (t : g.Joint G K) (j : ℕ) :
    Joint g L G D R j (K * normCost L * R.cost j) where
  sup a := (continuous_source g L G h t _).weaken (by
    rw [mul_assoc (K * normCost L)]
    exact mul_le_mul_of_nonneg_left (R.input_bound D a) (mul_nonneg h (cost_nn L)))
  mass a := (integrable_source g L G h t _).weaken (by
    rw [mul_assoc (K * normCost L)]
    exact mul_le_mul_of_nonneg_left (R.input_bound D a) (mul_nonneg h (cost_nn L)))
  point {u} a := by
    have p := point_source g L G h t (R.input D u)
    rw [mul_assoc (K * normCost L)]
    exact ⟨p.1,p.2.trans (mul_le_mul_of_nonneg_left (R.input_bound D a)
      (mul_nonneg h (cost_nn L)))⟩
  agree a := by
    rw [R.input_map D a (incl _ _)]
    exact common g L G _

end

/-! ## One constant covers both time spaces and every microscopic spectral basis -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable (D : JacobiBasis 0) (R : Samples)

theorem uniform_inverse (H : Tangent) (p : A < B) (j : ℕ) :
    ∃ (L : PhaseLinear.Source H A B) (G : Solver H.system A B)
        (R : Samples) (C : ℝ), 0 ≤ C ∧
      ∀ (D : JacobiBasis 0) {a b σ}, ∀ g : Dilation A B a b σ, Joint g L G D R j C := by
  obtain ⟨G,K,h,k⟩ := H.inverse p
  obtain ⟨L⟩ := source_exists H A B
  obtain ⟨R⟩ := samples_exist
  refine ⟨L,G,R,_,mul_nonneg (mul_nonneg h (cost_nn L)) (R.cost_nn j),?_⟩
  exact fun D {_ _ _} g => joint g L G D R h (g.joint G k) j

theorem sup_linear {u v : ℤ → ℤ → Paths a b}
    (r : Mixed wt 0 wt j u) (s : Mixed wt 0 wt j v) (c : ℂ) :
    cy g L G (R.input D (c • u + v)) =
      c • cy g L G (R.input D u) + cy g L G (R.input D v) ∧
    cz g L G (R.input D (c • u + v)) =
      c • cz g L G (R.input D u) + cz g L G (R.input D v) := by
  rw [R.input_linear D r s]
  constructor <;> funext i <;> simp only [cy,cz,Pi.add_apply,Pi.smul_apply,map_add,map_smul]

theorem mass_linear {u v : ℤ → ℤ → Data a b}
    (r : Mixed wt 0 wt j u) (s : Mixed wt 0 wt j v) (c : ℂ) :
    my g L G (R.input D (c • u + v)) =
      c • my g L G (R.input D u) + my g L G (R.input D v) ∧
    mz g L G (R.input D (c • u + v)) =
      c • mz g L G (R.input D u) + mz g L G (R.input D v) := by
  rw [R.input_linear D r s]
  constructor <;> funext i <;> simp only [my,mz,Pi.add_apply,Pi.smul_apply,map_add,map_smul]

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.joint
#print axioms MigrationGeometry.Carrier.TwoModes.uniform_inverse
#print axioms MigrationGeometry.Carrier.TwoModes.sup_linear
#print axioms MigrationGeometry.Carrier.TwoModes.mass_linear
