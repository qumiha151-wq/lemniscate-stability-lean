import LengthGrowth.ActualFlow.ScalePrimitivePull
import LengthGrowth.ActualFlow.ScaleJets

/-! The endpoint velocity depends only on the interior curvature and its
first derivative once the two endpoint slopes vanish. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

def endpointTerm (m k p u v : ℝ) : ℝ :=
  2 * p * v - 2*m*k^3*u + v^2/m - m*(3*k^2*u^2 + 2*k*u^3 + u^4/2)

variable {L m : ℝ} {K u v : ℝ → ℝ}

private theorem endpoint_algebra (hm : 0 < m) (k p u v : ℝ) :
    m * ((p + v/m)^2 + (1 - (k+u)^4)/2) =
      m * (p^2 + (1-k^4)/2) + endpointTerm m k p u v := by
  unfold endpointTerm
  field_simp
  ring

theorem endpoint_integrable (m : ℝ) (hK : ContDiff ℝ 1 K)
    (hu : ContinuousOn u (uIcc 0 L)) (hv : IntervalIntegrable v volume 0 L)
    (hv₂ : IntervalIntegrable (fun x => (v x)^2) volume 0 L) :
    IntervalIntegrable (fun x => endpointTerm m (K (m*x)) (deriv K (m*x)) (u x) (v x))
      volume 0 L := by
  have ck : Continuous (fun x => K (m*x)) :=
    hK.continuous.comp (continuous_const.mul continuous_id)
  have cp : Continuous (fun x => deriv K (m*x)) :=
    (contDiff_one_iff_deriv.mp hK).2.comp (continuous_const.mul continuous_id)
  have q : ContinuousOn (fun x => K (m*x)) (uIcc 0 L) := ck.continuousOn
  have c : ContinuousOn (fun x => 2*m*(K (m*x))^3*u x) (uIcc 0 L) :=
    (continuousOn_const.mul (q.pow 3)).mul hu
  have d : ContinuousOn (fun x => m*(3*(K (m*x))^2*(u x)^2 +
      2*K (m*x)*(u x)^3 + (u x)^4/2)) (uIcc 0 L) :=
    continuousOn_const.mul ((((continuousOn_const.mul (q.pow 2)).mul (hu.pow 2)).add
      ((continuousOn_const.mul q).mul (hu.pow 3))).add ((hu.pow 4).div_const 2))
  exact (((hv.continuousOn_mul (cp.const_mul 2).continuousOn).sub
    c.intervalIntegrable).add (hv₂.div_const m)).sub d.intervalIntegrable

private theorem scaled_add_deriv (hm : 0 < m) (hK : ContDiff ℝ 1 K) {x z : ℝ}
    (hu : HasDerivAt u z x) :
    deriv (K + fun r => u (r/m)) (m*x) = deriv K (m*x) + z/m := by
  have he : HasDerivAt u z (m*x/m) := by rw [mul_div_cancel_left₀ _ hm.ne']; exact hu
  have hs : HasDerivAt (fun r => u (r/m)) (z/m) (m*x) := by
    refine (he.comp (m*x) ((hasDerivAt_id' (m*x)).div_const m)).congr_deriv ?_
    ring
  exact (((hK.differentiable one_ne_zero) (m*x)).hasDerivAt.add hs).deriv

theorem endpoint_identity (hm : 0 < m) (hK : ContDiff ℝ 1 K)
    (hk : deriv K (m*L) = 0) (hu : ContinuousOn u (uIcc 0 L))
    (hv : IntervalIntegrable v volume 0 L)
    (hv₂ : IntervalIntegrable (fun x => (v x)^2) volume 0 L)
    (hd : ∀ᵐ x ∂volume.restrict (uIoc 0 L), HasDerivAt u (v x) x)
    (he : HasDerivAt u 0 L) :
    Quarter.G (K + fun y => u (y/m)) (m*L) = Quarter.G K (m*L) +
      ∫ x in (0:ℝ)..L, endpointTerm m (K (m*x)) (deriv K (m*x)) (u x) (v x) := by
  have hc := hK.continuous
  have hp := (contDiff_one_iff_deriv.mp hK).2
  have ci : Continuous (fun x => m * ((deriv K (m*x))^2 + (1 - (K (m*x))^4)/2)) := by
    fun_prop
  unfold Quarter.G
  rw [scaled_add_deriv hm hK he, hk, zero_div, add_zero, mul_zero, mul_zero, zero_add,
    zero_add, scaled_integral m L, scaled_integral m L, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (ci.intervalIntegrable 0 L) (endpoint_integrable m hK hu hv hv₂)]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [hd] with x hx
  rw [scaled_add_deriv hm hK hx, Pi.add_apply, mul_div_cancel_left₀ _ hm.ne']
  exact endpoint_algebra hm _ _ _ _

theorem truncated_endpoint (a : Profile) (hL : 1 ≤ L) :
    deriv (truncated a L) L = 0 := by
  have h : truncated a L =ᶠ[𝓝 L] (fun _ => 1) := by
    filter_upwards [Ioi_mem_nhds (show L/5 < L by linarith)] with y hy
    rw [truncated, core_zero hL (show L/5 ≤ y from le_of_lt hy), zero_mul, add_zero]
  rw [h.deriv_eq, deriv_const]

theorem velocity_endpoint_weak (a : Profile) (hm : 0 < m) (hsize : 1 ≤ m*L)
    (hu : ContinuousOn u (uIcc 0 L)) (hv : MemLp v 2 (volume.restrict (uIoc 0 L)))
    (hd : ∀ᵐ x ∂volume.restrict (uIoc 0 L), HasDerivAt u (v x) x)
    (he : HasDerivAt u 0 L) :
    let K := truncated a (m*L)
    Quarter.G (K + fun y => u (y/m)) (m*L) = Quarter.G K (m*L) +
      ∫ x in (0:ℝ)..L, endpointTerm m (K (m*x)) (deriv K (m*x)) (u x) (v x) := by
  let : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) L)) := by
    unfold uIoc
    infer_instance
  exact endpoint_identity hm ((truncated_smooth a (m*L)).of_le (by simp))
    (truncated_endpoint a hsize) hu
    (intervalIntegrable_iff.mpr (hv.integrable (by norm_num)))
    (intervalIntegrable_iff.mpr ((memLp_two_iff_integrable_sq hv.1).mp hv)) hd he

theorem velocity_endpoint (a : Profile) (hm : 0 < m) (hsize : 1 ≤ m*L)
    (hu : ContDiff ℝ 1 u) (he : deriv u L = 0) :
    let K := truncated a (m*L)
    Quarter.G (K + fun y => u (y/m)) (m*L) = Quarter.G K (m*L) +
      ∫ x in (0:ℝ)..L, endpointTerm m (K (m*x)) (deriv K (m*x)) (u x) (deriv u x) := by
  obtain ⟨du, cu⟩ := contDiff_one_iff_deriv.mp hu
  exact endpoint_identity hm ((truncated_smooth a (m*L)).of_le (by simp))
    (truncated_endpoint a hsize) hu.continuous.continuousOn (cu.intervalIntegrable 0 L)
    ((cu.pow 2).intervalIntegrable 0 L)
    (Eventually.of_forall fun x => (du x).hasDerivAt) ((du L).hasDerivAt.congr_deriv he)

#print axioms endpoint_integrable
#print axioms endpoint_identity
#print axioms truncated_endpoint
#print axioms velocity_endpoint_weak
#print axioms velocity_endpoint

end LengthGrowth.RotatingFront.Rows.Join
