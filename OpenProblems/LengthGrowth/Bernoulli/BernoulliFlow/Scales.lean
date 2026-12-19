import BernoulliFlow.Inertia

/-! # Dilation and positivity for the centroid moment -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


variable (p : ClosedFrenetCurve)

theorem length_work : (∫ s in (0:ℝ)..p.period,p.curvature s*P p s)= -p.period := by
  have a : Continuous (fun s => p.curvature s*P p s) := p.curvature_continuous.mul (P_c p)
  have h := periodic_integral p (Q_p p) (Q_d p) (continuous_const.add a)
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable ..)
    (a.intervalIntegrable ..),intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at h
  linarith only [h]

theorem inertia_work : (∫ s in (0:ℝ)..p.period,W p s*P p s)= -3*inertia p := by
  have a : Continuous (fun s => W p s*P p s) := (W_c p).mul (P_c p)
  have b : Continuous (fun s => 3*r2 p s) := (r2_c p).const_mul _
  have d (s : ℝ) : HasDerivAt (r2 p*Q p) (3*r2 p s+W p s*P p s) s := by
    apply ((r2_d p s).mul (Q_d p s)).congr_deriv
    rw [W]
    linarith only [split p s]
  have h := periodic_integral p (f:=r2 p*Q p) (by
    intro x; simp only [Pi.mul_apply,r2,Z_p p x,Q_p p x]) d (b.add a)
  rw [intervalIntegral.integral_add (b.intervalIntegrable ..) (a.intervalIntegrable ..),
    intervalIntegral.integral_const_mul] at h
  unfold inertia
  linarith only [h]

theorem moment_lower : p.period^2 ≤ 2*p.energy*inertia p := by
  have a := interval_integral_mul_sq_le p.curvature_continuous (P_c p) p.period_pos.le
  rw [length_work,neg_sq] at a
  have b : (∫ s in (0:ℝ)..p.period,P p s^2) ≤ inertia p :=
    intervalIntegral.integral_mono_on p.period_pos.le (((P_c p).pow 2).intervalIntegrable ..)
      ((r2_c p).intervalIntegrable ..) (fun x _ =>
        (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (split p x))
  have z : 0≤(∫ s in (0:ℝ)..p.period,p.curvature s^2) :=
    intervalIntegral.integral_nonneg_of_forall p.period_pos.le (fun _ => sq_nonneg _)
  unfold ClosedFrenetCurve.energy
  linarith only [a,mul_le_mul_of_nonneg_left b z]

theorem moment_pos : 0 < inertia p := by
  have z : 0≤p.energy := by
    have a : 0≤(∫ s in (0:ℝ)..p.period,p.curvature s^2) :=
      intervalIntegral.integral_nonneg_of_forall p.period_pos.le (fun _ => sq_nonneg _)
    unfold ClosedFrenetCurve.energy
    positivity
  by_contra! h
  exact (sq_pos_of_pos p.period_pos).not_ge ((moment_lower p).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))

theorem bending_pos : 0<p.energy := by
  have b := pos_of_mul_pos_left ((sq_pos_of_pos p.period_pos).trans_le (moment_lower p))
    (moment_pos p).le
  linarith only [b]

end BernoulliFlow

#print axioms BernoulliFlow.moment_lower
#print axioms BernoulliFlow.inertia_work
