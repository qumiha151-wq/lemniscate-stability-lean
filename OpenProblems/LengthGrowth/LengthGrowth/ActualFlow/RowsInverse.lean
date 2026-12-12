import LengthGrowth.ActualFlow.RowsRange
import LengthGrowth.ActualFlow.RowsEstimates
import LengthGrowth.ActualFlow.RowsDensity
import LengthGrowth.ActualFlow.RowsFourth
import LengthGrowth.ActualFlow.RowsOnto
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 950000

def Inverts (L : D →L[ℂ] H) (R : H →L[ℂ] D) : Prop :=
  L.comp R = ContinuousLinearMap.id ℂ H ∧ R.comp L = ContinuousLinearMap.id ℂ D

theorem coercive {z : ℂ} (hz : -(1/4) ≤ z.re) (d : D) :
    ‖d‖ ≤ 60*‖pencil (farL 0) z d‖ := by
  obtain ⟨x,p,t,_,q⟩ := estimates hz d
  exact full_estimate z d (domain_ibp d) t x p q

/-- No extension operator or Fourier transform is used. Closed range
comes from the energy estimate, density from the integer exponential modes. -/
theorem base_inverse {z : ℂ} (hz : -(1/4) ≤ z.re) :
    ∃ R : H →L[ℂ] D, Inverts (pencil (farL 0) z) R ∧
      ‖R‖ ≤ 60 ∧ ‖(coordL 1).comp R‖ ≤ 61/10 ∧
      ∀ f : H, (1+‖z‖)*‖(R f).val 0‖ ≤ 10*‖f‖ ∧ scale z * lower (R f) ≤ 40*‖f‖ := by
  have hd (f : H) (hf : ∀ d, inner ℂ (pencil (farL 0) z d) f = 0) : f = 0 :=
    laplace_unique f (fun n => moments_zero hz f hf _ (by positivity))
  obtain ⟨R,hr,hl⟩ := onto_of_bound _ (coercive hz) hd
  have he (f : H) : pencil (farL 0) z (R f) = f := DFunLike.congr_fun hr f
  refine ⟨R,⟨hr,hl⟩,inverse_bound _ (coercive hz) R hr,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    simpa only [he] using! (estimates hz (R f)).2.1
  · intro f
    have t := estimates hz (R f)
    rw [he] at t
    exact ⟨t.2.2.1,t.2.2.2.1⟩

theorem scaled_op (T : H →L[ℂ] H) {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (h : ∀ f : H, m*‖T f‖ ≤ b * ‖f‖) : m*‖T‖ ≤ b := by
  rw [mul_comm,← le_div_iff₀ hm]
  apply T.opNorm_le_bound (div_nonneg hb hm.le)
  intro f
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  exact h f

theorem composition_bound {K : D →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ d : D, ‖K d‖ ≤ M * lower d) {R : H →L[ℂ] D} {z : ℂ}
    (h : ∀ f : H, scale z * lower (R f) ≤ 40*‖f‖) :
    scale z * ‖K.comp R‖ ≤ 40*M := by
  have hp := zero_lt_one.trans_le (scale_ge z)
  apply scaled_op _ hp (by positivity)
  intro f
  exact (mul_le_mul_of_nonneg_left (hK (R f)) hp.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left (h f) hM])

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.base_inverse
