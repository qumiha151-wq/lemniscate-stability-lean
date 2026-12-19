import BernoulliFlow.Copies

/-! # Exact equality data on every arclength copy of the lemniscate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow Model
namespace Copy

variable (a : Copy)

theorem iso (y z : ℂ) : inner ℝ (a.u*y) (a.u*z)=inner ℝ y z := by
  have k : a.u*conj a.u=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,a.unit,one_pow,Complex.ofReal_one]
  rw [Complex.inner,Complex.inner,map_mul,
    show a.u*z*(conj a.u*conj y)=a.u*conj a.u*(z*conj y) by ring,k,one_mul]

theorem centered (s : ℝ) : centerVec a.path s=a.r • (a.u*X (a.arg s)) := by
  rw [centerVec,a.path_center,sub_zero];rfl

theorem support (s : ℝ) : P a.path s= -a.r*K (a.arg s)^3/27 := by
  rw [P,centered,real_inner_smul_right,ClosedFrenetCurve.normal]
  change a.r*inner ℝ (Complex.I*(a.u*T (a.arg s))) (a.u*X (a.arg s))=_
  rw [mul_left_comm Complex.I,a.iso,X_support]
  ring

theorem radius (s : ℝ) : r2 a.path s=a.r^2*K (a.arg s)^2/9 := by
  rw [r2,centered,norm_smul,Real.norm_eq_abs,abs_of_pos a.pos,norm_mul,a.unit,one_mul,
    mul_pow,X_sq];ring

theorem radial (s : ℝ) : G a.path s=0 := by
  rw [G,radius,support]
  change K (a.arg s)/a.r*(_)+_=0
  field_simp [a.pos.ne']
  ring

theorem expands (s : ℝ) : a.path.force s= -(15/(2*a.r^4))*P a.path s := by
  rw [support]
  change -2/9*K (a.arg s)^3/a.r^3+(K (a.arg s)/a.r)^3/2=_
  field_simp [a.pos.ne']
  ring

theorem coefficient : coeff a.path=3/(2*a.r^4) := by
  rw [(adapted a.path a.expands a.radial).1];ring

theorem critical (s : ℝ) : J a.path s=0 := (adapted a.path a.expands a.radial).2 s
theorem identity (s : ℝ) : coeff a.path*r2 a.path s=a.path.curvature s^2/6 := by
  rw [coefficient,radius]
  change _=(K (a.arg s)/a.r)^2/6
  field_simp [a.pos.ne']
  ring

theorem exact_energy : a.path.energy=18*π/(a.r*ell) := by
  have l := a.path_energy
  change 2*a.path.energy*(a.r*ell)=_ at l
  rw [eq_div_iff (mul_pos a.pos ell_pos).ne']
  linarith only [l]

theorem exact_inertia : inertia a.path=4*π*a.r^3/ell := by
  have h := coeff_eq a.path
  rw [coefficient,exact_energy] at h
  field_simp [a.pos.ne',ell_pos.ne'] at h ⊢
  linarith only [h]

theorem exact_entropy : entropy a.path=23328*π^4/ell^4 := by
  rw [entropy,exact_energy,exact_inertia]
  field_simp [a.pos.ne',ell_pos.ne']
  ring

end Copy

end BernoulliFlow

#print axioms BernoulliFlow.Copy.exact_entropy
#print axioms BernoulliFlow.Copy.radial
#print axioms BernoulliFlow.Copy.critical
