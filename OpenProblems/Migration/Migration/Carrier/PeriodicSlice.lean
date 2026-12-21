import Migration.Carrier.EnergySide

/-! # A zero-turning cell with arbitrary positive speed and geometric stress -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

structure Slice where
  σ : ℝ → ℝ
  θ : ℝ → ℝ
  k : ℝ → ℝ
  p : ℝ → ℝ
  force : ℝ → ℝ
  reg : ∀ s, 0 < σ s
  cs : Continuous σ
  cf : Continuous force
  ps : Function.Periodic σ (2*π)
  pt : Function.Periodic θ (2*π)
  dt : ∀ s, HasDerivAt θ (σ s * k s) s
  dk : ∀ s, HasDerivAt k (σ s * p s) s
  dp : ∀ s, HasDerivAt p (σ s * (force s - k s^3/2)) s

namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

theorem ct : Continuous A.θ := continuous_iff_continuousAt.mpr fun s => (A.dt s).continuousAt
theorem ck : Continuous A.k := continuous_iff_continuousAt.mpr fun s => (A.dk s).continuousAt
theorem cp : Continuous A.p := continuous_iff_continuousAt.mpr fun s => (A.dp s).continuousAt

theorem pk : Function.Periodic A.k (2*π) := by
  intro s
  have e := Jet.periodic_d A.dt A.pt s
  rw [A.ps s] at e
  exact mul_left_cancel₀ (A.reg s).ne' e

theorem pp : Function.Periodic A.p (2*π) := by
  intro s
  have e := Jet.periodic_d A.dk A.pk s
  rw [A.ps s] at e
  exact mul_left_cancel₀ (A.reg s).ne' e

def total (f : ℝ → ℝ) := moment A.σ f
def len := A.total (fun _ => 1)
def energy := A.total (fun s => A.k s ^2)/2
def loss := A.total (fun s => A.force s ^2)
def span := width A.θ
def advance := A.total (fun s => cos (A.θ s))
def offset := A.total (fun s => sin (A.θ s))

theorem total_nn (h : ∀ s, 0 ≤ f s) : 0 ≤ A.total f :=
  intervalIntegral.integral_nonneg period_pos.le fun s _ => mul_nonneg (A.reg s).le (h s)

theorem len_pos : 0 < A.len := by
  apply intervalIntegral.integral_pos period_pos
    (A.cs.mul continuous_const).continuousOn
    (fun s _ => mul_nonneg (A.reg s).le zero_le_one)
  exact ⟨0,left_mem,mul_pos (A.reg _) one_pos⟩

theorem energy_nn : 0 ≤ A.energy :=
  div_nonneg (A.total_nn fun _ => sq_nonneg _) two_pos.le

theorem loss_nn : 0 ≤ A.loss := A.total_nn fun _ => sq_nonneg _

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.len_pos
#print axioms MigrationGeometry.Carrier.Slice.pk
#print axioms MigrationGeometry.Carrier.Slice.energy_nn
