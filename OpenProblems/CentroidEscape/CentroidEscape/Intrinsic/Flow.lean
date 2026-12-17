import CentroidEscape.Intrinsic.Reconstruction

/-! Reflection, periodic extension and removal of tangential velocity. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

def Escaping (L c : ℝ) : Prop :=
    ∃ γ : ℝ → ℝ → Plane,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.1 p.2) {p | -1/4 < p.1} ∧
      (∀ t, Function.Periodic (γ t) (2*L) ∧ ContDiff ℝ ∞ (γ t)) ∧
      (∀ t, 0 ≤ t → ∀ s, 0 < ‖deriv (γ t) s‖) ∧
      (∀ t, 0 ≤ t → ∀ s, HasDerivAt (fun r => γ r s)
        ((-curveElasticForce (γ t) s) • curveUnitNormal (γ t) s) t) ∧
      (∀ t, 0 ≤ t → curveCentroidX (2*L) (γ t) = (1+4*t)^(1/4:ℝ) * c) ∧
      Tendsto (fun t => curveCentroidX (2*L) (γ t)) atTop atTop

/-- Reflect once, repeat periodically and remove the tangential velocity. -/
theorem HalfArc.escape {L : ℝ} {z : ℝ → State} (h : HalfArc L z) :
    Escaping L ((∫ r in (0:ℝ)..L, z r 0)/L) := by
  have hL := h.pos
  have hz : ∀ s ∈ Icc (0:ℝ) L, HasDerivAt z (field (z s)) s := fun s _ => h.equation s
  have h0 := h.left
  have hfix := h.right
  have hu := h.horizontal
  have hw := h.vertical
  have hT : 0 < 2*L := by linarith
  have he : doubled z L 0 = doubled z L (2*L) := by
    rw [doubled_at_zero hL.le, doubled_at_end hL h0]
  have hf : ∀ s ∈ Icc (0:ℝ) (2*L),
      HasDerivAt (doubled z L) (field (doubled z L s)) s :=
    fun s hs => doubled_solves hz hfix hs
  let q := periodize (doubled z L) hT
  have hq : ∀ s, HasDerivAt q (field (q s)) s := periodize_solves hT he hf
  have hunit : ∀ s, tangentSquare (q s) = 1 := by
    intro s
    exact doubled_unit_tangent hL.le hz hfix hu hw
      (Ico_subset_Icc_self (toIcoMod_mem_Ico' hT s))
  have hi : (∫ s in 0..2*L, q s 0) = 2 * ∫ x in (0:ℝ)..L, z x 0 := by
    have heq : (∫ s in 0..2*L, q s 0) = ∫ s in 0..2*L, doubled z L s 0 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hT.le]
      intro s hs
      exact congrFun (periodize_eq hT he hs) 0
    rw [heq, doubled_x_integral hL hz hfix]
  have hp := periodize_periodic (doubled z L) hT
  have hP : 2*L ≠ 0 := by positivity
  have rate (t : ℝ) (ht : 0 ≤ t) :
      curveCentroidX (2*L) (coherentExpandingCurve hq hp hP t) =
      (1+4*t)^(1/4:ℝ) * ((∫ r in (0:ℝ)..L, z r 0)/L) := by
    rw [coherentExpandingCurve_centroid hq hunit hp hP ht,expandingCurve_centroid_x hq hunit ht,hi]
    unfold expanderRadius
    field_simp
  refine ⟨coherentExpandingCurve hq hp hP, ?_, ?_, ?_, ?_, rate, ?_⟩
  · intro p ht
    exact (coherentExpandingCurve_joint_smoothAt hq hp hP ht).contDiffWithinAt
  · intro t
    exact ⟨coherentExpandingCurve_periodic hq hp hP t,
      coherentExpandingCurve_spatial_smooth hq hp hP t⟩
  · intro t ht s
    exact reparametrized_spatial_speed_pos hq hunit hp hP ht s
  · intro t ht s
    exact coherentExpandingCurve_geometric_FEF hq hunit hp hP ht s
  · apply (positive_centroid_escapes (lt_trans (by norm_num) h.positive_mean)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (rate t ht).symm

theorem escape_of_family {s : Family} (h : Sound s) (g : Aligned s) (r : Samples s) :
    ∃ L c : ℝ, 0 < L ∧ L ≤ 15/2 ∧ 1/60 < c ∧ Escaping L c := by
  obtain ⟨L,v,k⟩ := (paths s).half h g r
  exact ⟨L,_,k.pos,k.size,k.positive_mean,k.escape⟩

end

end CentroidEscape.Intrinsic
