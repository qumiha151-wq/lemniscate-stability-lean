import Migration.Carrier.Frequency.CellGap

/-! # Both changes of coefficients for Banach-valued data on the cell -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {ξ : ℝ} {μ : ι → ℝ} {F : ι → ℝ → ℂ} {u v : ℝ → ℂ}

def synth (ξ : ℝ) (F : ι → ℝ → ℂ) (x : ι → E) (n : ℤ) :=
  ∑' i, cf ξ (F i) n • x i

def analyze (ξ : ℝ) (F : ι → ℝ → ℂ) (y : ℤ → E) (i : ι) :=
  ∑' n, conj (cf ξ (F i) n) • y n

def OrderSum {I : Type*} (w : I → ℝ) (k : ℕ) (x : I → E) :=
  Summable (fun i => w i ^ k * ‖x i‖)

def orderNorm {I : Type*} (w : I → ℝ) (k : ℕ) (x : I → E) :=
  ∑' i, w i ^ k * ‖x i‖

theorem CellOrtho.synthesis (a : CellOrtho u v ξ μ F) (h : |ξ| ≤ 1)
    {k : ℕ} {x : ι → E} (s : OrderSum (eig ∘ μ) k x) :
    (∀ n, Summable (fun i => cf ξ (F i) n • x i)) ∧
    OrderSum wt k (synth ξ F x) ∧
    orderNorm wt k (synth ξ F x) ≤ cellCost u v k * orderNorm (eig ∘ μ) k x :=
  (a.estimates h k).1.banach (fun _ _ => le_rfl) s

theorem CellOrtho.analysis (a : CellOrtho u v ξ μ F) (h : |ξ| ≤ 1)
    {k : ℕ} {y : ℤ → E} (s : OrderSum wt k y) :
    (∀ i, Summable (fun n => conj (cf ξ (F i) n) • y n)) ∧
    OrderSum (eig ∘ μ) k (analyze ξ F y) ∧
    orderNorm (eig ∘ μ) k (analyze ξ F y) ≤ 2*cellCost u v k * orderNorm wt k y :=
  (a.estimates h k).2.banach (fun n i => by rw [RCLike.norm_conj]; exact le_rfl) s

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.CellOrtho.synthesis
#print axioms MigrationGeometry.Carrier.Frequency.CellOrtho.analysis
