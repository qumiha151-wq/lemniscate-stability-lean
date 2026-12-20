import SolitonClassification.Sheets.HalfVelocity

/-! # Both smooth half-wave solvers have the same zero-time fiber -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
variable {θ : ℝ} {z : Frame} {J K : Window}
    (k : Zero θ) (i : 0<z.1.2) (j : Prepared θ span z J)

include k i j

theorem Prepared.same_base :
    ∀ᶠ w in 𝓝 ((0:Defects),z), J ((0,0,w.1),w.2)=driftHalf w.1 w.2 := by
  have h : Tendsto (fun w : Defects × Frame => (((0,0,w.1),w.2) : Start Coeff Frame))
      (𝓝 (0,z)) (𝓝 ((0,0,0),z)) :=
    ((tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (continuous_fst.tendsto _))).prodMk_nhds
        (continuous_snd.tendsto _))
  have y := LocalStep.solves j
  have u : Continuous (fun w : Defects × Frame => w.2.1.2) := by fun_prop
  have r : ∀ᶠ w in 𝓝 ((0:Defects),z), 0<w.2.1.2 := (u.tendsto _).eventually (lt_mem_nhds i)
  filter_upwards [h.eventually y,r] with w a b
  obtain ⟨f,c,d⟩ := a
  have l := frozen_solves (probe θ span) (windowForce span)
    (show ((0,w.1),w.2)∈admissibleAt span from in_arena _ b)
  unfold ScaledPath at c l
  have s := c.unique l ((admissible_open span).preimage inflate_smooth.continuous)
    ((window_cd span).comp inflate_smooth.contDiffOn (fun _ m => m)) (right_mem_Icc.mpr zero_le_one)
  exact d.symm.trans (s.trans (common_mean k _ b))

theorem Prepared.half_pulse {c : ℕ → ℝ} {p : ℕ → Defects}
    (l : Tendsto c atTop atTop) (b : Tendsto p atTop (𝓝 0)) :
    Pulse (halfMap J p c) z c (halfVelocity z) (fderiv ℝ halfVelocity z) := by
  apply LocalStep.pulse j l (l.inv_tendsto_atTop.prodMk_nhds b)
  have t : Continuous (fun y : Frame => y.1.2) := by fun_prop
  filter_upwards [(t.tendsto z).eventually (lt_mem_nhds i)] with y h
  exact (common_mean k 0 h).trans (congrFun drift_zero _)
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Prepared.same_base
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Prepared.half_pulse
