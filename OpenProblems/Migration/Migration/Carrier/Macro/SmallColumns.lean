import Migration.Carrier.Macro.MatrixAssembly

/-! # One order of gain gives uniformly small omitted columns -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

variable {T : Slot → Slot → E →L[ℂ] F} {P : DataSum E →L[ℂ] DataSum F}
  {R : ℝ} {p q : ℕ}

theorem large_size (R : ℝ) : ∀ᶠ i : Slot in cofinite, R ≤ size i := by
  have h := size_sum.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(R^2+1) by positivity))
  filter_upwards [h] with i e
  have o := size_pos i
  change 1/size i^2 < 1/(R^2+1) at e
  rw [div_lt_div_iff₀ (sq_pos_of_pos o) (by positivity),one_mul,one_mul] at e
  by_contra! v
  nlinarith only [e,mul_pos (sub_pos.mpr v) (show 0 < R+size i from add_pos (o.trans v) o)]

theorem EntryBound.tail (h : EntryBound 1 0 T) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ j in cofinite, (∑' i, ‖T i j‖) ≤ ε := by
  obtain ⟨R,_,v⟩ := h.columns
  filter_upwards [large_size (R/ε)] with j e
  have z := (v j).2
  rw [pow_one,pow_zero,mul_one] at z
  rw [div_le_iff₀ p] at e
  exact le_of_mul_le_mul_left (z.trans e) (size_pos j)

theorem Assembles.bound (h : Assembles P T) (j : Slot)
    (s : Summable fun i => ‖T i j‖) (x : E) :
    ‖P (put j x)‖ ≤ (∑' i, ‖T i j‖) * ‖x‖ := by
  apply hasSum_le _ (data_size _) (s.hasSum.mul_right _)
  intro i
  rw [h i j x]
  exact (T i j).le_opNorm _

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.EntryBound.tail
#print axioms MigrationGeometry.Carrier.Macro.Assembles.bound
