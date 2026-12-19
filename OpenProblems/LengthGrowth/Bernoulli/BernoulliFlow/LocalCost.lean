import BernoulliFlow.Difference

/-! # First-order comparison formulas using only position, tangent and curvature -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow
variable (p q : ClosedFrenetCurve)

def h (x : ℝ) := p.curvature x-q.curvature x
def v (x : ℝ) := ‖U p q x‖^2
def z2 (x : ℝ) := ‖Z p q x‖^2
def cross (x : ℝ) := inner ℝ (centerVec q x) (Z p q x)

@[fun_prop] theorem h_c : Continuous (h p q) := p.curvature_continuous.sub q.curvature_continuous
@[fun_prop] theorem v_c : Continuous (v p q) := (U_c p q).norm.pow 2
@[fun_prop] theorem z2_c : Continuous (z2 p q) := (Z_c p q).norm.pow 2
@[fun_prop] theorem cross_c : Continuous (cross p q) := (center_c q).inner (Z_c p q)

theorem chord (x : ℝ) : inner ℝ (p.tangent x) (q.tangent x)=1-v p q x/2 := by
  rw [v,U,Pi.sub_apply,norm_sub_sq_real,p.tangent_unit,q.tangent_unit]
  ring

theorem work_first (x : ℝ) :
    work p (Z p q) (U p q) (V p q) x=p.curvature x*h p q x+
      (p.curvature x*q.curvature x-tension p x)*v p q x/2+
      2*coeff p*(z2 p q x+cross p q x) := by
  have k : inner ℝ (p.normal x) (q.normal x)=1-v p q x/2 :=
    (rotate_inner _ _).trans (chord p q x)
  have a : inner ℝ (p.tangent x) (U p q x)=v p q x/2 := by
    rw [U,Pi.sub_apply,inner_sub_right,real_inner_self_eq_norm_sq,p.tangent_unit,chord]
    ring
  have b : inner ℝ (centerVec p x) (Z p q x)=z2 p q x+cross p q x := by
    have r : centerVec p x=Z p q x+centerVec q x := (sub_add_cancel ..).symm
    rw [r,inner_add_left,real_inner_self_eq_norm_sq,z2,cross]
  rw [work,a,b,V,Pi.sub_apply,inner_sub_right,B,B,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,k,real_inner_self_eq_norm_sq,p.normal_unit,h]
  ring

theorem work_second (x : ℝ) :
    work q (Z p q) (U p q) (V p q) x=q.curvature x*h p q x+
      (tension q x-p.curvature x*q.curvature x)*v p q x/2+
      2*coeff q*cross p q x := by
  have k : inner ℝ (q.normal x) (p.normal x)=1-v p q x/2 :=
    (real_inner_comm ..).trans ((rotate_inner _ _).trans (chord p q x))
  have a : inner ℝ (q.tangent x) (U p q x)= -v p q x/2 := by
    rw [U,Pi.sub_apply,inner_sub_right,real_inner_self_eq_norm_sq,q.tangent_unit,
      real_inner_comm,chord]
    ring
  rw [work,a,V,Pi.sub_apply,inner_sub_right,B,B,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,k,real_inner_self_eq_norm_sq,q.normal_unit,h,cross]
  ring

def cost (x : ℝ) :=
  h p q x^2+(p.curvature x*q.curvature x-(tension p x+tension q x)/2)*v p q x+
    2*coeff p*z2 p q x+2*(coeff p-coeff q)*cross p q x

theorem cost_eq (x : ℝ) :
    work p (Z p q) (U p q) (V p q) x-work q (Z p q) (U p q) (V p q) x=cost p q x := by
  rw [work_first,work_second,cost,h]
  ring

@[fun_prop] theorem work_c (r : ClosedFrenetCurve) :
    Continuous (work r (Z p q) (U p q) (V p q)) := by
  have t := r.tangent_continuous
  have c := center_c r
  unfold work
  fun_prop

theorem comparison (l : p.period=q.period) (a : ∀ x,J q x=0) :
    (∫ x in (0:ℝ)..p.period,J p x*normalShift p q x)=∫ x in (0:ℝ)..p.period,cost p q x := by
  simp_rw [←cost_eq p q]
  rw [intervalIntegral.integral_sub ((work_c p q p).intervalIntegrable ..)
    ((work_c p q q).intervalIntegrable ..),compare_zero p q l a,sub_zero,shifted_work p q l]

end BernoulliFlow

#print axioms BernoulliFlow.comparison
