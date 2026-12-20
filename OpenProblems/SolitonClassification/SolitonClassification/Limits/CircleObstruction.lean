import SolitonClassification.Limits.OscillatoryModes

/-! # A nonconstant periodic variation forces a nonzero integral -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased
variable {q L : ℝ} {D : ℝ → State} (a : LinearPeriod (circle q) L D)
    (s : q^2=3*γ)
include a s

def vector (q : ℝ) (z : State) :=
  ((longitudinal q*X z:ℝ):ℂ)+((transverse q*bend q z-lead q*size q z:ℝ):ℂ)*Complex.I

def factor (q : ℝ) : ℂ := ((longitudinal q+transverse q)/2:ℝ)
def flipped (q : ℝ) : ℂ := ((longitudinal q-transverse q)/2:ℝ)
def radial (q : ℝ) : ℂ := -(lead q:ℂ)*Complex.I

theorem resolve (t : ℝ) :
    rotation q t*vector q (D t)=factor q*forward q (D 0)+
      flipped q*(rotation q t*backward q (D t))+radial q*(rotation q t*size q (D t)) := by
  rw [←invariant a s t,factor,flipped,radial,vector,forward,backward]
  push_cast
  ring

theorem total : (∫ t in (0:ℝ)..L, rotation q t*vector q (D t))=
    (L:ℂ)*(factor q*forward q (D 0)) := by
  have c := continuous_iff_continuousAt.mpr fun t => (reverse_d a s t).continuousAt
  have k := continuous_iff_continuousAt.mpr fun t => (radial_d a s t).continuousAt
  simp_rw [resolve a s]
  erw [intervalIntegral.integral_add
      ((continuous_const.add (c.const_mul _)).intervalIntegrable _ _)
      ((k.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const ((c.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (flipped q),intervalIntegral.integral_const_mul (radial q),
    reverse_mean a s,radial_mean a s,mul_zero,mul_zero,add_zero,add_zero,
    intervalIntegral.integral_const,sub_zero,Complex.real_smul]

theorem obstruction : (∫ t in (0:ℝ)..L, rotation q t*vector q (D t))≠0 := by
  rw [total a s]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr a.pos.ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (nonzero s) two_ne_zero)) (active a s))

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.resolve
#print axioms ClosedSimilarity.Limits.Selected.Response.total
#print axioms ClosedSimilarity.Limits.Selected.Response.obstruction
