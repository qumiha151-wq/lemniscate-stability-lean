import LengthGrowth.ActualFlow.LoopAngle
import LengthGrowth.ActualFlow.LoopCurve

/-! Reconstruction on the initial slice. Periodicity of an actual real
tangent angle gives zero net turning. No smoothness is assumed of k. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {R : ℝ} {k g : ℝ → ℝ}

theorem initial_curvature (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R)
    (ha : EqOn g (reflected R k) (Icc 0 (4*R))) :
    ∀ᵐ x : ℝ, x ∈ Ioo 0 R → HasDerivAt g (k x) x := by
  filter_upwards [phase_deriv_ae hk] with x hx
  intro hi
  have h : x ∈ uIcc 0 R := by
    rw [uIcc_of_le (zero_le_one.trans hR)]
    exact Ioo_subset_Icc_self hi
  have he : g =ᶠ[𝓝 x] (fun y => -phase R k y) := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with y hy
    exact (ha (show y ∈ Icc 0 (4*R) from ⟨hy.1.le,by linarith [hy.2]⟩)).trans
      (reflected_first hR hy.2.le)
  have hd := (hx h).neg
  rw [neg_neg] at hd
  exact hd.congr_of_eventuallyEq he

theorem closure_criterion (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Function.Periodic g (4*R) ∧
      EqOn g (reflected R k) (Icc 0 (4*R)) ∧
      loopPoint g (4*R) = ((4 * position R k : ℝ) : ℂ) ∧
      (Function.Periodic (loopPoint g) (4*R) ↔ position R k = 0) := by
  obtain ⟨g,hg,hp,ha,hc,hs⟩ := angle_extension hR hk
  have he : loopPoint g (4*R) = ((4 * position R k : ℝ) : ℂ) := by
    simp only [loopPoint,hc,hs,Complex.ofReal_zero,mul_zero,add_zero]
  refine ⟨g,hg,hp,ha,he,?_⟩
  constructor
  · intro h
    have e := h 0
    rw [zero_add,he] at e
    simpa [loopPoint] using e
  · intro h
    exact loop_periodic hg hp (by rw [hc,h,mul_zero]) hs

structure InitialLoop (R : ℝ) (k : ℝ → ℝ) where
  angle : ℝ → ℝ
  cont : Continuous angle
  lift_period : Function.Periodic angle (4*R)
  mirror : EqOn angle (reflected R k) (Icc 0 (4*R))
  curvature : ∀ᵐ x : ℝ, x ∈ Ioo 0 R → HasDerivAt angle (k x) x
  closed : Function.Periodic (loopPoint angle) (4*R)
  smooth : ContDiff ℝ 1 (loopPoint angle)
  tangent : ∀ x, HasDerivAt (loopPoint angle) (loopTangent angle x) x
  unit : ∀ x, ‖deriv (loopPoint angle) x‖ = 1
  length : (∫ x in (0:ℝ)..4*R, ‖deriv (loopPoint angle) x‖) = 4*R

theorem initial_loop (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R)
    (hQ : position R k = 0) : Nonempty (InitialLoop R k) := by
  obtain ⟨g,hg,hp,ha,_,h⟩ := closure_criterion hR hk
  have hu (x : ℝ) : ‖deriv (loopPoint g) x‖ = 1 := by
    rw [(loop_deriv hg x).deriv,loop_unit]
  refine ⟨⟨g,hg,hp,ha,initial_curvature hR hk ha,h.mpr hQ,loop_smooth hg,loop_deriv hg,hu,?_⟩⟩
  simp only [hu,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.initial_loop
#print axioms LengthGrowth.RotatingFront.Rows.Join.closure_criterion
