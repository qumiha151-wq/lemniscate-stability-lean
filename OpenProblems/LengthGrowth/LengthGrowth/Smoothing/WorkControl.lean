import LengthGrowth.Smoothing.EnergyBalance

/-! # Bounds on each nonlinear term in the energy balance -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


theorem abs_against {f h : ℝ → ℝ} {M : ℝ} (cf : Continuous f) (ch : Continuous h)
    (b : ∀ x∈Icc (0:ℝ) 1, |f x|≤M) :
    |∫ x in (0:ℝ)..1,f x*h x| ≤ M*(∫ x in (0:ℝ)..1,|h x|) := by
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one ((cf.mul ch).abs.intervalIntegrable ..)
    ((ch.abs.const_mul _).intervalIntegrable ..)
  intro x hx
  simpa only [Pi.mul_apply,abs_mul] using mul_le_mul_of_nonneg_right (b x hx) (abs_nonneg (h x))

theorem L1_K {g : PeriodicRegularPosition} {m i : ℕ} {B H : ℝ} (s : Scale g m B H)
    (hi : i≤m) : (∫ x in (0:ℝ)..1,|K g i x|) ≤ B*H^(2*i) := by
  have a := abs_cs (K_c g i) (continuous_const (y:=(1:ℝ)))
  simp only [abs_one,mul_one,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at a
  have b := s.bp
  have h := s.hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←pow_mul,show 2*i*2=4*i by omega]
  exact a.trans ((s.lower i hi).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [s.b,sq_nonneg (B-1)]) (by positivity)))

namespace Scale
variable {g : PeriodicRegularPosition} {i : ℕ} {B H C E : ℝ}
  (s : Scale g (i+3) B H)
include s

theorem work (cp : 0≤C) (c : ∀ x∈Icc (0:ℝ) 1,|N g i x| ≤ C*H^(2*i+7)) :
    |workTerm g i| ≤ C*B*H^(4*i+11) := by
  have hh := s.hp
  have a := abs_against (N_c g i) (K_c g (i+2)) c
  simp_rw [mul_comm (N g i _) (K g (i+2) _)] at a
  have b := a.trans (mul_le_mul_of_nonneg_left (L1_K s (i:=i+2) (by omega)) (by positivity))
  rw [show 4*i+11=2*i+7+2*(i+2) by omega,pow_add H (2*i+7) (2*(i+2))]
  exact b.trans_eq (mul_mul_mul_comm ..)

theorem metric_bound (ep : 0≤E) (e : ∀ x∈Icc (0:ℝ) 1,|W g x| ≤ E*H^6) :
    |metricTerm g i| ≤ E*B*H^(4*i+10) := by
  have hh := s.hp
  have a := abs_against (W_c g) (h:=fun x => K g (i+1) x^2) ((K_c g _).pow 2) e
  simp_rw [abs_pow,sq_abs] at a
  have b := a.trans (mul_le_mul_of_nonneg_left (s.lower (i+1) (by omega)) (by positivity))
  rw [show 4*i+10=6+4*(i+1) by omega,pow_add H 6 (4*(i+1))]
  exact b.trans_eq (mul_mul_mul_comm ..)

theorem dilation (ep : 0≤E) (e : ∀ x∈Icc (0:ℝ) 1,|W g x| ≤ E*H^6) :
    |dilationTerm g i| ≤ (2*(i+1:ℝ)+1)*(E*B*H^(4*i+10)) := by
  have hh := s.hp
  have a := abs_against (W_c g) (continuous_const (y:=(1:ℝ))) e
  simp only [mul_one,abs_one,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at a
  rw [dilationTerm,mul_assoc,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*(i+1:ℝ)+1),
    abs_mul,abs_of_nonneg (A_nonneg _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b := mul_le_mul a (s.lower (i+1) (by omega)) (A_nonneg g _) (by positivity)
  rw [show 4*i+10=6+4*(i+1) by omega,pow_add H 6 (4*(i+1))]
  exact b.trans_eq (mul_mul_mul_comm ..)

end Scale

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.Scale.work
#print axioms LengthGrowth.Smoothing.Scale.metric_bound
#print axioms LengthGrowth.Smoothing.Scale.dilation
