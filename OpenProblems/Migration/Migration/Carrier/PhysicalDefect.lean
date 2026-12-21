import Migration.Carrier.DiagonalBound

/-! # Spatial estimates for the physical normal velocity plus elastic force with no divisor -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

def raw (Y : ℝ → ℝ → ℂ) (p : CellPoint) := profile Y p * ‖(sample Y p).z‖

theorem Cyclic.raw_repeats (r : Cyclic Y) (e : ℝ) : Repeats (fun q => raw Y (e,q)) := by
  constructor
  · intro t a x
    simp only [raw,profile,sample_fast Y e t a x,Scale.coefficient,Scale.remainder,
      Scale.tailTerm,transverse,T_period x,k_period x]
  · intro x t a
    simp only [raw,profile,r.sample_slow e x t a]

variable (h : Control Y J δ)
include h

theorem Control.raw_smooth (p : CellPoint) (hp : p ∈ slab J δ) :
    ContDiffAt ℝ ∞ (raw Y) p :=
  (h.base.profile_smooth hp.2.2.1 (h.nz p hp)).mul
    ((h.base.sample_smooth (p := p) hp.2.2.1).z.norm ℝ (h.base.regular _ hp.2.2.1 _))

variable (r : Cyclic Y) (g : Follows Y J)
include r g

theorem Control.exact_error (he : e ∈ Icc (-δ) δ) (b : e ≠ 0) (ht : slowTime e τ ∈ J) :
    normalDefect (track Y e) τ = fun x => e^2 • raw Y (e,x,slowTime e τ,e*x) := by
  funext x
  have v := norm_ne_zero_iff.mpr (h.base.regular _ ht (e*x))
  rw [(div_eq_iff v).mp (h.identity r g he b ht x)]
  simp only [cellError,raw,smul_eq_mul,mul_assoc]
  rfl

theorem Control.spatial_error (c : IsCompact J) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J →
      ∀ x, ‖iteratedDeriv k (normalDefect (track Y e) τ) x‖ ≤ C*e^2 := by
  obtain ⟨C,p,j⟩ := diagonal_bound c h.raw_smooth r.raw_repeats k
  refine ⟨C,p,?_⟩
  intro e he b τ ht x
  rw [h.exact_error r g he b ht]
  have z := j e he _ ht x (e^2)
  rw [abs_of_nonneg (sq_nonneg e)] at z
  exact z

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Cyclic.raw_repeats
#print axioms MigrationGeometry.Carrier.Modulation.Control.raw_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Control.exact_error
#print axioms MigrationGeometry.Carrier.Modulation.Control.spatial_error
