import LengthGrowth.Smoothing.WorkControl

/-! # Absorbing all lower-order terms at a universal threshold -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


theorem balance_estimate (i : ℕ) {B : ℝ} (bp : 1≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ {g : PeriodicRegularPosition} {H : ℝ},Scale g (i+3) B H →
      balance g i ≤ -2*A g (i+3)+C*H^(4*i+11) := by
  obtain ⟨C,cp,c⟩ := (remainder_form i).estimate bp
  obtain ⟨E,ep,e⟩ := metric_form.estimate bp
  have b : 0<B := zero_lt_one.trans_le bp
  refine ⟨2*(C*B)+E*B+(2*(i+1:ℝ)+1)*(E*B),by positivity,?_⟩
  intro g H s
  have w := s.work cp (fun x hx => c s (by omega) hx)
  have m := s.metric_bound ep (fun x hx => e s (by omega) hx)
  have d := s.dilation ep (fun x hx => e s (by omega) hx)
  have h := pow_le_pow_right₀ s.h (show 4*i+10 ≤ 4*i+11 by omega)
  have u := m.trans (mul_le_mul_of_nonneg_left h (show 0≤E*B by positivity))
  have v := d.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (show 0≤E*B by positivity)) (by positivity))
  unfold balance
  linarith only [(abs_le.mp w).1,(abs_le.mp u).1,(abs_le.mp v).2]

theorem absorption (i : ℕ) {B : ℝ} (bp : 1≤B) :
    ∃ M : ℝ,1≤M ∧ ∀ g : PeriodicRegularPosition,A g 0≤B → M≤A g (i+1) →
      balance g i ≤ -A g (i+3) := by
  obtain ⟨C,cp,c⟩ := balance_estimate i bp
  have b : 0<B := zero_lt_one.trans_le bp
  have p : 1≤C+1 := le_add_of_nonneg_left cp
  refine ⟨B*(C+1)^(4*(i+1)),one_le_mul_of_one_le_of_one_le bp (one_le_pow₀ p),?_⟩
  intro g cap big
  obtain ⟨H,s⟩ := make_scale g (m:=i+3) (by omega) bp cap
  have y : C+1≤H := by
    by_contra! a
    have k := pow_lt_pow_left₀ a s.hp.le (show 4*(i+1)≠0 by omega)
    exact (not_le_of_gt (mul_lt_mul_of_pos_left k b)) (big.trans (s.lower (i+1) (by omega)))
  apply (c s).trans
  have h := mul_le_mul_of_nonneg_right y (pow_nonneg s.hp.le (4*i+11))
  have e := s.top
  rw [show 4*(i+3)=4*i+11+1 by omega,pow_succ] at e
  linarith only [one_le_pow₀ (n:=4*i+11) s.h,h,e]

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.absorption
