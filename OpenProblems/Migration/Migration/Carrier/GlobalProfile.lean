import Migration.Carrier.RepeatBounds

/-! # Global quantitative bounds and nondegeneracy for every real pair of phases -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}

theorem Cyclic.repeats (r : Cyclic Y) (e : ℝ) :
    Repeats (fun q => sample Y (e,q)) :=
  ⟨sample_fast Y e,r.sample_slow e⟩

theorem Cyclic.error (r : Cyclic Y) (e : ℝ) : Repeats (cellError Y e) := by
  constructor
  · intro t a x
    simp only [cellError,profile,sample_fast Y e t a x,
      Scale.coefficient,Scale.remainder,Scale.tailTerm,transverse,T_period x,k_period x]
  · intro x t a
    simp only [cellError,profile,r.sample_slow e x t a]

variable (h : Control Y J δ) (r : Cyclic Y)
include h r

theorem Control.range :
    ∃ l H : ℝ, 0 < l ∧ ∀ e ∈ Icc (-δ) δ, ∀ t ∈ J, ∀ x a,
      ‖factor Y (e,x,t,a)‖ ∈ Icc l H := by
  obtain ⟨L,b⟩ := h.inverse.zero
  obtain ⟨H,d⟩ := h.amplitude.zero
  have z : 0 < max 1 L := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨(max 1 L)⁻¹,H,inv_pos.mpr z,?_⟩
  intro e he t ht x a
  obtain ⟨q,hq,u⟩ := ((r.repeats e).comp (fun D => D.value e)).pick ht x a
  change factor Y (e,x,t,a) = factor Y (e,q) at u
  rw [u]
  refine ⟨?_,d _ ⟨he,hq⟩⟩
  apply (inv_le_comm₀ z (norm_pos_iff.mpr (h.nz _ ⟨he,hq⟩))).mpr
  rw [← norm_inv]
  exact (b _ ⟨he,hq⟩).trans (le_max_right ..)

theorem Control.global_error (c : IsCompact J) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, ∀ t ∈ J, ∀ x a,
      ‖iteratedFDeriv ℝ k (cellError Y e) (x,t,a)‖ ≤ C*e^2 := by
  obtain ⟨C,l,b⟩ := h.smooth_error c k
  refine ⟨C,l,?_⟩
  intro e he t ht x a
  obtain ⟨q,hq,u⟩ := ((r.error e).jets k).pick ht x a
  rw [u]
  exact b e he q hq

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Cyclic.error
#print axioms MigrationGeometry.Carrier.Modulation.Control.range
#print axioms MigrationGeometry.Carrier.Modulation.Control.global_error
