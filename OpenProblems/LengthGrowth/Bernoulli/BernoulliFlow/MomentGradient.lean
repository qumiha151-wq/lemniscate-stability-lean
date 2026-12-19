import BernoulliFlow.MovingMoment

/-! # An exact decomposition orthogonal to dilations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


variable (p : ClosedFrenetCurve)

def coeff := p.energy/(3*inertia p)
def J (s : ℝ) := p.force s-coeff p*W p s
def loss := ∫ s in (0:ℝ)..p.period,p.force s*J p s
def entropy := p.energy^3*inertia p

theorem coeff_pos : 0 < coeff p :=
  div_pos (bending_pos p) (mul_pos (by norm_num) (moment_pos p))
theorem coeff_eq : coeff p*(3*inertia p)=p.energy :=
  div_mul_cancel₀ _ (mul_pos (by norm_num) (moment_pos p)).ne'

@[fun_prop] theorem J_c : Continuous (J p) :=
  p.force_continuous.sub ((W_c p).const_mul _)

theorem dilations : (∫ s in (0:ℝ)..p.period,J p s*P p s)=0 := by
  have f : Continuous (fun s => p.force s*P p s) := p.force_continuous.mul (P_c p)
  have w : Continuous (fun s => coeff p*(W p s*P p s)) := ((W_c p).mul (P_c p)).const_mul _
  have e (s : ℝ) : J p s*P p s=p.force s*P p s-coeff p*(W p s*P p s) := by
    rw [J,sub_mul,mul_assoc]
  simp_rw [e]
  rw [intervalIntegral.integral_sub (f.intervalIntegrable ..) (w.intervalIntegrable ..),
      force_work,intervalIntegral.integral_const_mul,inertia_work]
  linarith only [coeff_eq p]

theorem loss_rate : loss p=p.dissipation-coeff p*response p := by
  have f : Continuous (fun s => p.force s^2) := p.force_continuous.pow 2
  have w : Continuous (fun s => coeff p*(p.force s*W p s)) :=
    (p.force_continuous.mul (W_c p)).const_mul _
  have e (s : ℝ) : p.force s*J p s=p.force s^2-coeff p*(p.force s*W p s) := by
    rw [J];ring
  unfold loss
  simp_rw [e]
  rw [intervalIntegral.integral_sub (f.intervalIntegrable ..) (w.intervalIntegrable ..),
    intervalIntegral.integral_const_mul]
  rfl

theorem loss_split :
    loss p=(∫ s in (0:ℝ)..p.period,J p s^2+coeff p*(G p s*J p s)) := by
  have e (s : ℝ) : p.force s*J p s=J p s^2+coeff p*(G p s*J p s)-
      5*coeff p*(J p s*P p s) := by
    unfold J G W;ring
  unfold loss
  simp_rw [e]
  rw [intervalIntegral.integral_sub (f:=fun s => J p s^2+coeff p*(G p s*J p s))
    (g:=fun s => 5*coeff p*(J p s*P p s))
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,
    dilations,mul_zero,sub_zero]

theorem mechanical {a g j b z : ℝ} :
    j^2+a*(g*j)=
    (j+a/2*(g-b*z))^2+a*b*(j*z)-a^2/4*(g-b*z)^2 := by ring

theorem test_bound (b : ℝ) {z : ℝ → ℝ} (cz : Continuous z) :
    coeff p*b*(∫ s in (0:ℝ)..p.period,J p s*z s)-
      (coeff p)^2/4*(∫ s in (0:ℝ)..p.period,(G p s-b*z s)^2) ≤ loss p := by
  rw [loss_split,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (f:=fun s => coeff p*b*(J p s*z s))
      (g:=fun s => coeff p^2/4*(G p s-b*z s)^2)
      (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop)]
  apply intervalIntegral.integral_mono_on p.period_pos.le
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop)
  intro s _
  rw [mechanical (b:=b) (z:=z s)]
  linarith only [sq_nonneg (J p s+coeff p/2*(G p s-b*z s))]

end BernoulliFlow

#print axioms BernoulliFlow.dilations
#print axioms BernoulliFlow.loss_split
#print axioms BernoulliFlow.test_bound
