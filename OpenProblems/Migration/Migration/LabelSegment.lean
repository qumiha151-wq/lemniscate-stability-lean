import Migration.LabelRun
import Migration.LabelBudget

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel
open Evolution

variable (P : Panel)

def Bending : Prop := ∀ a ∈ Ioc 0 P.S,
  jetEn 1 (P.f a) ≤ 400^2 * (P.ρ a * (1-‖centreDir P.f a‖)^3)

def Growth (E : ℝ) : Prop :=
  ∀ a ∈ Ioo 0 P.S, Windows (P.orbit a) (P.t a) E

theorem segment (cap : P.Bending) {E : ℝ} (growth : P.Growth E)
    {C : ℝ → ℝ} (cc : ContinuousOn C (Icc 0 P.S))
    (dc : ∀ a ∈ Ioo 0 P.S, DifferentiableAt ℝ C a)
    (inc : ∀ a ∈ Ioo 0 P.S, 0 ≤ deriv C a)
    (source : ∀ a ∈ Ioo 0 P.S, P.loadMass a * Real.exp E ≤ (deriv C a)^2) :
    Segment (P.seen 0) (P.seen P.S) (C P.S-C 0) := by
  have st := P.st.comp P.run.smooth
  have t0 : 0 ≤ (P.t ∘ P.run.χ) 0 := by rw [Function.comp_apply,P.same P.start]; exact P.t0
  have h := P.run.flows.segment_of_windows P.run.data.origin P.run.data.phase P.run.data.scale
    P.run.data.pos P.run.data.periodic_phase P.run.data.periodic_curve P.run.data.velocity
    st.continuous.continuousOn t0 P.run.pos st.contDiffOn P.size
  have cb (a : ℝ) (ha : a ∈ Ioc 0 P.S) :
      jetEn 1 (liftedPhase (centreDir (P.f ∘ P.run.χ)) (P.f ∘ P.run.χ) P.run.L a) ≤
        400^2 * P.run.r a := by
    apply P.run.data.bend
    change jetEn 1 (P.f (P.run.χ a)) ≤
      400^2 * (P.ρ (P.run.χ a) * (1-‖centreDir P.f (P.run.χ a)‖)^3)
    rw [P.same (Ioc_subset_Icc_self ha)]
    exact cap a ha
  have w (a : ℝ) (ha : a ∈ Ioo 0 P.S) :
      Windows (P.run.B a).position ((P.t ∘ P.run.χ) a) E := by
    rw [Function.comp_apply,P.same (Ioo_subset_Icc_self ha)]
    exact growth a ha
  have s := h cb cc dc inc (E := fun _ => E) w
    (fun a ha => by rw [P.mass (Ioo_subset_Icc_self ha)]; exact source a ha)
  rw [Function.comp_apply,Function.comp_apply,P.same P.start,P.same P.final_mem] at s
  exact s

theorem segment_le {Y Z : ℝ → ℂ} {u v : ℝ} (h : Segment Y Z u) (le : u ≤ v) :
    Segment Y Z v := by
  refine ⟨h.grow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (HeightWeight.nonneg ..)),h.finish⟩
  exact mul_le_mul_of_nonneg_left le (by norm_num)

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.segment
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.segment_le
