import LengthGrowth.Smoothing.JetEvolution

/-! # All rates in normalized arclength coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


def W (g : PeriodicRegularPosition) := pull g 4 (metric g)
def N (g : PeriodicRegularPosition) (i : ℕ) := pull g (i+5) (R i g)
def N' (g : PeriodicRegularPosition) (i : ℕ) := pull g (i+5+1) (D (R i) g)

variable (g : PeriodicRegularPosition) (i : ℕ)

theorem W_c : Continuous (W g) := pull_c g _ (metric_form.smooth g).continuous
theorem N_c : Continuous (N g i) := pull_c g _ ((remainder_form i).smooth g).continuous
theorem N'_c : Continuous (N' g i) :=
  pull_c g _ ((remainder_form i).differentiate.smooth g).continuous

theorem N_d (x : ℝ) : HasDerivAt (N g i) (N' g i x) x :=
  pull_d g _ (((remainder_form i).smooth g).differentiable (by simp)) x

theorem N_ends : N g i 1=N g i 0 := by
  have b : g.arclengthInverse g.length=g.period := by
    have h := g.arclength_inverse_right g.period
    rwa [g.arclength_length] at h
  have z := (remainder_form i).periodic g 0
  rw [zero_add] at z
  rw [N,pull,pull,mul_zero,mul_one,g.inverse_zero,b,z]

theorem W_integral :
    (∫ x in (0:ℝ)..1,W g x)=g.length^3*materialLengthRate g.position g.period := by
  have b := pull_int g 3 (metric_form.smooth g).continuous
  unfold materialLengthRate
  simp_rw [←metric_eq g]
  exact b

theorem N_step (x : ℝ) : N g (i+1) x=N' g i x-W g x*K g (i+1) x := by
  simp only [N,N',K,W,pull,R,Pi.sub_apply,Pi.mul_apply,fieldK]
  rw [show i+1+5=i+5+1 by omega,show i+5+1=4+(i+1+1) by omega,
    pow_add g.length 4 (i+1+1)]
  ring

theorem rate_c : Continuous (rate i g) := by
  have a := ((Form.base i).smooth g).continuous
  have b := ((Form.base (i+4)).smooth g).continuous
  have d := ((remainder_form i).smooth g).continuous
  have e := (metric_form.smooth g).continuous
  unfold rate
  fun_prop

theorem pull_rate (x : ℝ) :
    pull g (2*i+1+4+1) (rate i g) x=
    2*(K g i x*(N g i x-K g (i+4) x))+W g x*K g i x^2 := by
  simp only [pull,K,N,W,rate,fieldK]
  rw [show i+4+1=i+5 by omega]
  simp only [pow_add,pow_mul]
  ring

theorem rate_step (x : ℝ) :
    pull g (2*(i+1)+1+4+1) (rate (i+1) g) x=
    2*(K g (i+1) x*N' g i x)-2*(K g (i+1) x*K g (i+5) x)-W g x*K g (i+1) x^2 := by
  rw [pull_rate,N_step,show i+1+4=i+5 by omega]
  ring

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.rate_step
#print axioms LengthGrowth.Smoothing.W_integral
