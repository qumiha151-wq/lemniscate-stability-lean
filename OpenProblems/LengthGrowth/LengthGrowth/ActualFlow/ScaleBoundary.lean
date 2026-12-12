import LengthGrowth.ActualFlow.ScaleSource

/-! The same odd and even boundary conditions apply to the physical
curvature and to the perturbation in the moving reference coordinate. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


def mixed (L : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ iteratedDeriv 2 u 0 = 0 ∧
  iteratedDeriv 1 u L = 0 ∧ iteratedDeriv 3 u L = 0

theorem mixed_truncated {a : Profile} (h : Matching.Front a) {L : ℝ} (hL : 1 ≤ L) :
    mixed L (truncated a L) := by
  have he : truncated a L =ᶠ[𝓝 0] a.k := by
    filter_upwards [Iio_mem_nhds (by linarith : (0:ℝ) < L/8)] with x hx
    rw [truncated,core_one hL hx.le,one_mul,add_sub_cancel]
  have hr : truncated a L =ᶠ[𝓝 L] (fun _ => 1) := by
    filter_upwards [Ioi_mem_nhds (by linarith : L/5 < L)] with x hx
    rw [truncated,core_zero hL hx.le,zero_mul,add_zero]
  refine ⟨he.eq_of_nhds.trans h.left_boundary.1,?_,?_,?_⟩
  · rw [he.iteratedDeriv_eq 2]
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using h.left_boundary.2
  · rw [hr.iteratedDeriv_eq 1,iteratedDeriv_const,if_neg (by decide)]
  · rw [hr.iteratedDeriv_eq 3,iteratedDeriv_const,if_neg (by decide)]

theorem restore_mixed {a : Profile} (h : Matching.Front a) {L b : ℝ}
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hl : 1 ≤ L+b)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v) :
    mixed (L+b) (restore a L b v) ↔ mixed L v := by
  have hp := stretch_pos hL hb
  have hK : ContDiff ℝ 4 (truncated a (L+b)) :=
    contDiff_infty.mp (truncated_smooth a (L+b)) 4
  have hu := physical_smooth (stretch L b) hv
  have ht : ContDiff ℝ 2 (deriv (deriv (truncated a (L+b)))) :=
    (show ContDiff ℝ 3 (deriv (truncated a (L+b))) from hK.deriv').deriv'
  have hvv : ContDiff ℝ 2 (deriv (deriv (physical (stretch L b) v))) :=
    (show ContDiff ℝ 3 (deriv (physical (stretch L b) v)) from hu.deriv').deriv'
  obtain ⟨d1,d2,_⟩ := four_add hK hu
  have d3 : deriv (deriv (deriv (truncated a (L+b) + physical (stretch L b) v))) =
      deriv (deriv (deriv (truncated a (L+b)))) +
      deriv (deriv (deriv (physical (stretch L b) v))) := by
    rw [d2]
    exact funext fun x => (((ht.differentiable (by norm_num)) x).hasDerivAt.add
      ((hvv.differentiable (by norm_num)) x).hasDerivAt).deriv
  obtain ⟨h₀,h₂,h₁,h₃⟩ := mixed_truncated h hl
  have at0 := physical_deriv hp hv 2 (by decide) 0
  have at1 := physical_deriv hp hv 1 (by decide) L
  have at3 := physical_deriv hp hv 3 (by decide) L
  rw [mul_zero] at at0
  rw [stretch_mul hL b] at at1 at3
  rw [restore_eq]
  unfold mixed
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h₁ h₂ h₃ at0 at1 at3 ⊢
  rw [d3,d2,d1,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,h₀,h₂,h₁,h₃,
    at0,at1,at3,physical,zero_div]
  simp [hp.ne']


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.restore_mixed
