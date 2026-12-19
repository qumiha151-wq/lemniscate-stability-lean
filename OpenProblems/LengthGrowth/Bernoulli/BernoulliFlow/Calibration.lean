import BernoulliFlow.LocalCost

/-! # Exact comparison of bending and inertia with a stationary reference -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow

variable (p q : ClosedFrenetCurve)

theorem r2_eq (x : ℝ) : r2 p x-r2 q x=z2 p q x+2*cross p q x := by
  have a : centerVec p x=Z p q x+centerVec q x := (sub_add_cancel ..).symm
  rw [r2,r2,a,norm_add_sq_real,real_inner_comm,cross,z2]
  ring

def energyDensity (a : ℝ) (s : ℝ) := p.curvature s^2/2+a*r2 p s

@[fun_prop] theorem ed_c (a : ℝ) : Continuous (energyDensity p a) := by
  have k := p.curvature_continuous
  unfold energyDensity;fun_prop

theorem ed_int (a : ℝ) :
    (∫ x in (0:ℝ)..p.period,energyDensity p a x)=p.energy+a*inertia p := by
  unfold energyDensity
  rw [intervalIntegral.integral_add (f:=fun s => p.curvature s^2/2)
      (g:=fun s => a*r2 p s)
      (((p.curvature_continuous.pow 2).div_const _).intervalIntegrable ..)
      (((r2_c p).const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul]
  rfl

def excessDensity (x : ℝ) := h p q x^2/2+coeff q*z2 p q x+
  (p.curvature x*q.curvature x-tension q x)*v p q x/2

theorem density_eq (x : ℝ) :
    excessDensity p q x=energyDensity p (coeff q) x-energyDensity q (coeff q) x-
      work q (Z p q) (U p q) (V p q) x := by
  have e := r2_eq p q x
  rw [excessDensity,energyDensity,energyDensity,work_second,h]
  linear_combination -coeff q*e

theorem calibration (l : p.period=q.period) (a : ∀ x,J q x=0) :
    p.energy-q.energy+coeff q*(inertia p-inertia q)=
      ∫ x in (0:ℝ)..p.period,excessDensity p q x := by
  simp_rw [density_eq]
  rw [intervalIntegral.integral_sub (f:=fun x =>
    energyDensity p (coeff q) x-energyDensity q (coeff q) x)
    (((ed_c p _).sub (ed_c q _)).intervalIntegrable ..)
    ((work_c p q q).intervalIntegrable ..),compare_zero p q l a,sub_zero,
    intervalIntegral.integral_sub ((ed_c p _).intervalIntegrable ..) ((ed_c q _).intervalIntegrable ..),
    ed_int,l,ed_int]
  ring

theorem gap_B (x : ℝ) (b : coeff q*r2 q x=q.curvature x^2/6) :
    excessDensity p q x=h p q x^2/2+coeff q*z2 p q x+
      (q.curvature x*h p q x/2-q.curvature x^2/6)*v p q x := by
  rw [excessDensity,tension,b,h];ring

theorem cost_B (x : ℝ) (b : coeff q*r2 q x=q.curvature x^2/6) :
    cost p q x=h p q x^2+2*coeff p*z2 p q x+2*(coeff p-coeff q)*cross p q x+
      (coeff p*r2 p x/2-5/12*q.curvature x^2-q.curvature x*h p q x/2-
        3/4*h p q x^2)*v p q x := by
  rw [cost,tension,tension,b,h];ring

end BernoulliFlow

#print axioms BernoulliFlow.calibration
#print axioms BernoulliFlow.cost_B
#print axioms BernoulliFlow.gap_B
