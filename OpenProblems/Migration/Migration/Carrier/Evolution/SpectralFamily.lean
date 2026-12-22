import Migration.Carrier.Evolution.MixedColumns

/-! # Simultaneous evolution of a family of spectral channels -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ δ : ℝ} {c : ℝ × ℝ → ℝ} {j k : ℕ} {M : ℤ → ℝ}
  {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : I → ℝ} {x : ℤ → I → E}
namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ) (S : Scale a b E)

def traj (μ : I → ℝ) (x : ℤ → I → E) (n : ℤ) (i : I) :=
  h.path g S (μ i) (Function.swap x i) n

def amplitude (μ : I → ℝ) (x : ℤ → I → E) (n : ℤ) (i : I) :=
  S.out (h.traj g S μ x n i)

def speed (μ : I → ℝ) (x : ℤ → I → E) (n : ℤ) (i : I) :=
  h.velocity g S (μ i) (Function.swap x i) n

theorem evolution (s : Mixed wt k (eig ∘ μ) j x) (n : ℤ) (i : I) :
    Evolves (h.traj g S μ x n i) (S.into (h.speed g S μ x n i)) ∧
    HasSum (fun m => h.multiplier g m * h.traj g S μ x (n-m) i)
      (h.product g (μ i) (S.into ∘ Function.swap x i) n) ∧
    h.traj g S μ x n i ⟨start (μ i) a b,start_in (μ i) g.le⟩ = 0 :=
  h.channel g S (μ i) ((s.flip wt_pos (fun l => eig_pos (μ l))).row i) n

theorem family_agrees (μ : I → ℝ) (x : ℤ → I → E) :
    h.traj g S μ x =
      h.traj g (massScale a b) μ (fun n => S.into ∘ x n) ∧
    (fun n => S.into ∘ h.speed g S μ x n) =
      h.speed g (massScale a b) μ (fun n => S.into ∘ x n) :=
  ⟨rfl,funext fun n => funext fun i =>
    congrFun (h.agreement g S (μ i) (Function.swap x i)).2.2 n⟩

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.evolution
#print axioms MigrationGeometry.Carrier.Evolution.Rate.family_agrees
