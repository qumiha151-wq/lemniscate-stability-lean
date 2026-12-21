import Migration.Carrier.CoefficientCalculus

/-! # Uniform bounds of the full coefficient maps, including the high derivative matrix -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J)
include h r c

theorem Control.full_jac : Coefficient J δ (fun p => jac p.2.1 (expanded Y p)) := by
  obtain ⟨_,w⟩ := h.expansion r
  apply coefficient_mk c (fun p hp => (w p hp).2.1)
  intro e
  constructor
  · intro t a x
    simp only [expanded,sample_fast Y e t a x,jac_period x]
  · intro x t a
    simp only [expanded,r.sample_slow e x t a]

theorem Control.frozen_jac : Coefficient J δ (fun p => jac p.2.1 (reference Y p)) := by
  obtain ⟨_,w⟩ := h.expansion r
  apply coefficient_mk c (fun p hp => (w p hp).2.2.1)
  intro e
  constructor
  · intro t a x
    simp only [reference,sample_fast Y e t a x,jac_period x]
  · intro x t a
    simp only [reference,r.sample_slow e x t a]

namespace Horizontal

def higher (Y : ℝ → ℝ → ℂ) (p : CellPoint) :=
  (jac p.2.1 (expanded Y p)).comp (matrix p.2.1)

theorem higher_coefficient : Coefficient J δ (higher Y) := by
  apply (h.full_jac r c).comp _ c
  apply coefficient_mk c (fun p _ => matrix_smooth.contDiffAt.comp p contDiffAt_snd.fst)
  exact fun _ => ⟨fun _ _ => matrix_period,fun _ _ _ => rfl⟩

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Control.full_jac
#print axioms MigrationGeometry.Carrier.Modulation.Control.frozen_jac
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.higher_coefficient
