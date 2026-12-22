import Migration.Carrier.Evolution.ChannelBounds

/-! # No spectral gap is needed for the differentiated product estimate -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E] {x : ℤ → E} {δ : ℝ}
namespace Rate
variable {h : Rate c A B d} {g : Clock A B a b σ} (S : Scale a b E)
  {ν : ℝ}

theorem Bounds.drag (bnd : Bounds h g ν k M) (s : OrderSum wt k x) :
    OrderSum wt k (h.drag g S ν x) ∧
    orderNorm wt k (h.drag g S ν x) ≤ d⁻¹ * mom M k * orderNorm wt k x := by
  rw [h.drag_eq g S ν s]
  have b (n z) : ‖(ν:ℂ) • S.out (h.productEntry g ν n (S.into z))‖ ≤
      d⁻¹ * M n * ‖z‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc,le_inv_mul_iff₀ h.pos,
      ← mul_assoc]
    exact S.bound (bnd.both n).2 z
  have e := (combine_bound (bnd.major.scale (inv_nonneg.mpr h.pos.le)) s _ b).2
  rwa [mom_scale] at e

theorem Bounds.trace (bnd : Bounds h g ν k M) {f : ℤ → Data a b} (s : OrderSum wt k f) :
    OrderSum wt k (h.solve g ν f) ∧
    orderNorm wt k (h.solve g ν f) ≤ mom M k * orderNorm wt k f :=
  (combine_bound bnd.major s (fun n => ⇑(h.entry g ν n)) (fun n => (bnd.both n).1.point)).2

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.Bounds.drag
#print axioms MigrationGeometry.Carrier.Evolution.Rate.Bounds.trace
