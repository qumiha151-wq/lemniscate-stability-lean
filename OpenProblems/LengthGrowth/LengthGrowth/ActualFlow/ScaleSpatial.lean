import LengthGrowth.ActualFlow.ScaleAlgebra
import LengthGrowth.ActualFlow.ScaleModel
import LengthGrowth.ActualFlow.ScaleStretch

/-! The affine change of variables leaves just powers of the one
dilation factor in each spatial derivative, including at the ends. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching



def physical (m : ℝ) (v : ℝ → ℝ) (s : ℝ) := v (s/m)

variable {m : ℝ} {v u : ℝ → ℝ} {a : Profile}

theorem physical_smooth (m : ℝ) (hv : ContDiff ℝ 4 v) :
    ContDiff ℝ 4 (physical m v) := hv.comp (contDiff_id.div_const m)

theorem physical_deriv (hm : 0 < m) (hv : ContDiff ℝ 4 v)
    (n : ℕ) (hn : n ≤ 4) (x : ℝ) :
    iteratedDeriv n (physical m v) (m*x) = m⁻¹ ^ n * iteratedDeriv n v x := by
  have e : physical m v = fun s => v (m⁻¹ * s) := by
    funext s
    rw [physical,div_eq_inv_mul]
  have hc : ContDiff ℝ n v := hv.of_le (by exact_mod_cast hn)
  simp only [e, iteratedDeriv_comp_const_mul hc m⁻¹,inv_mul_cancel_left₀ hm.ne']

theorem variation_add (a : Profile) (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (s : ℝ) :
    variation a.k (u+v) s = variation a.k u s + variation a.k v s := by
  have hq : Continuous (deriv (deriv a.k)) := by
    rw [a.k_second]
    exact a.smooth.2.2.1.continuous.sub ((a.smooth.1.continuous.pow 3).div_const 2)
  have hr := hq.add (a.smooth.1.continuous.pow 3)
  have hi : IntervalIntegrable (fun r => (deriv (deriv a.k) r + a.k r^3)*u r) volume 0 s := (hr.mul hu.continuous).intervalIntegrable 0 s (μ := volume)
  have hj : IntervalIntegrable (fun r => (deriv (deriv a.k) r + a.k r^3)*v r) volume 0 s := (hr.mul hv.continuous).intervalIntegrable 0 s (μ := volume)
  unfold variation
  rw [(four_add hu hv).1]
  simp only [Pi.add_apply,mul_add]
  rw [intervalIntegral.integral_add hi hj]
  ring

theorem linearized_add (a : Profile) (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (s : ℝ) :
    linearized a.k (u+v) s = linearized a.k u s + linearized a.k v s := by
  obtain ⟨d1,d2,d4⟩ := four_add hu hv
  unfold linearized
  rw [variation_add a hu hv,d4,d2,d1]
  simp only [Pi.add_apply]
  ring

theorem far_scaled (hm : 0 < m) (hv : ContDiff ℝ 4 v) (ω x : ℝ) :
    farOperator ω (physical m v) (m*x) - farOperator ω v x =
      -(m⁻¹ ^ 4 - 1) * iteratedDeriv 4 v x -
      5/2 * (m⁻¹ ^ 2 - 1) * iteratedDeriv 2 v x -
      ω * (m⁻¹ - 1) * deriv v x := by
  have a := physical_deriv hm hv 4 le_rfl x
  have b := physical_deriv hm hv 2 (by decide) x
  have c := physical_deriv hm hv 1 (by decide) x
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,pow_one] at a b c ⊢
  rw [farOperator,farOperator,a,b,c,physical,mul_div_cancel_left₀ _ hm.ne']
  ring


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.linearized_add
#print axioms LengthGrowth.RotatingFront.Rows.Join.far_scaled
