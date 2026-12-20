import SolitonClassification.Ray.ReturnMotion

/-! # A stress bound at the initial end without any small initial jet assumption -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def initialCost (L : ℝ) := 2*L^2 + (1+L^3)*L^3

namespace Run

variable {L q c : ℝ} (z : Run L q c)

theorem origin_stress {s : ℝ} (i : s ∈ Icc 0 (L^3)) :
    ‖z.x.S s‖ ≤ initialCost L := by
  have m := z.passage.mark
  have l : 0 < L := by linarith [m.start]
  have r (t) (j : t ∈ Ico s (L^3)) : ‖z.x.X t‖ ≤ 1+L^3 := by
    have b := norm_add_le (z.x.X t-z.x.X 0) (z.x.X 0)
    rw [sub_add_cancel,show ‖z.x.X 0‖ = |z.x.F 0| by simp [Shot.X,z.x.G0]] at b
    linarith only [b,z.x.unit_speed (i.1.trans j.1),z.passage.initial,j.2]
  have b := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun t => (z.x.F t:ℂ)*Complex.I*z.x.T t) (C := 1+L^3)
    (fun t _ => (z.x.dS t).hasDerivWithinAt) (fun t j => by
      simpa using (z.x.components t).1.trans (r t j))
    _ (right_mem_Icc.mpr i.2)
  have d := (abs_norm_sub_norm_le _ _).trans b
  have u := z.x.jet_stress l (m.within _ (left_mem_Icc.mpr m.order))
  unfold initialCost
  linarith only [u,(abs_le.mp d).1,mul_nonneg (show 0 ≤ 1+L^3 by positivity) i.1]

theorem outward_stress (d : initialCost L ≤ z.R) {s : ℝ} (i : s ∈ Icc 0 (z.R^3)) :
    ‖z.x.S s‖ ≤ 2*z.R^2 := by
  rcases le_total s (L^3) with a|a
  · refine (z.origin_stress ⟨i.1,a⟩).trans (d.trans ?_)
    nlinarith only [z.passage.one]
  have m := z.passage.mark
  obtain ⟨r,j,rfl⟩ := cube_cover m.order (show s ∈ Icc (L^3) (z.R^3) from ⟨a,i.2⟩)
  have p : 0 < r := by linarith only [m.start,j.1]
  exact (z.x.jet_stress p (m.within r j)).trans (by gcongr; exact j.2)

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.outward_stress
