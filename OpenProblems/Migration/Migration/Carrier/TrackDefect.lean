import Migration.Carrier.ClosedTrack

/-! # Identify the two-scale scalar with the actual normal defect of the regular trajectory -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

theorem RegularOn.tangent (d : RegularOn Y J) (b : e ≠ 0) (h : slowTime e τ ∈ J) (x : ℝ) :
    deriv (track Y e τ) x = factor Y (e,x,slowTime e τ,e*x) * T x := by
  have j := d.smooth _ h
  have l := fun a => da_smooth (j a)
  exact (placed_d b (fast (smooth_slice j)) (fast (smooth_slice l))
    (fast (smooth_slice fun a => da_smooth (l a))) x).deriv

variable (h : Control Y J δ) (r : Cyclic Y)
include h r

theorem Control.immersed :
    ∃ l H : ℝ, 0 < l ∧ ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ τ, slowTime e τ ∈ J →
      ∀ x, ‖deriv (track Y e τ) x‖ ∈ Icc l H := by
  obtain ⟨l,H,d,j⟩ := h.range r
  refine ⟨l,H,d,?_⟩
  intro e he b τ ht x
  rw [h.base.tangent b ht,norm_mul,T_norm,mul_one]
  exact j e he _ ht x _

theorem Control.identity (g : Follows Y J) (he : e ∈ Icc (-δ) δ) (b : e ≠ 0)
    (ht : slowTime e τ ∈ J) (x : ℝ) :
    normalDefect (track Y e) τ x / ‖da Y (slowTime e τ) (e*x)‖ =
      cellError Y e (x,slowTime e τ,e*x) := by
  obtain ⟨l,_,p,d⟩ := h.range r
  have v : factor Y (e,x,slowTime e τ,e*x) ≠ 0 :=
    norm_pos_iff.mp (p.trans_le (d e he _ ht x _).1)
  have j := h.base.smooth _ ht
  have s := fun a => da_smooth (j a)
  have m := fun a => da_smooth (s a)
  have a := time_slice (j (e*x))
  rw [g _ ht] at a
  exact quadratic (Y := Y) (Z := da Y) (A := da (da Y)) (B := da (da (da Y))) b rfl
    (fast (smooth_slice j)) (fast (smooth_slice s)) (fast (smooth_slice m))
    (smooth_slice s) (smooth_slice fun u => da_smooth (m u)) a (time_slice (s _))
    (time_slice (m _)) (h.base.regular _ ht _) v

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.RegularOn.tangent
#print axioms MigrationGeometry.Carrier.Modulation.Control.immersed
#print axioms MigrationGeometry.Carrier.Modulation.Control.identity
