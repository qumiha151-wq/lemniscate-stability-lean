import SolitonClassification.Reflection.ReflectedTangent

/-! # The normal projection and the pure-expander equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Journey
variable (p : Journey)

theorem projected (s : ℝ) :
    p.point s*conj (p.direction s)=(p.amp s:ℂ)*p.offset s*conj (p.tangentLocal s) := by
  have r : p.basis s*conj (p.basis s)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,basis,spin_unit,one_pow,Complex.ofReal_one]
  rw [point,direction,map_mul]
  calc
    _ = (p.amp s:ℂ)*p.offset s*conj (p.tangentLocal s)*(p.basis s*conj (p.basis s)) := by ring
    _ = _ := by rw [r,mul_one]

theorem projection (s : ℝ) :
    -(p.point s).re*(p.direction s).im+(p.point s).im*(p.direction s).re=
      p.amp s*p.normal s := by
  have i := congrArg Complex.im (p.projected s)
  simp only [tangentLocal,offset,Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,
    Complex.add_im,Complex.add_re,Complex.sub_im,Complex.sub_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im] at i
  rw [normal]
  linear_combination i

theorem dilation (s : ℝ) :
    p.acceleration s+p.curvature s^3/2=
      -(-(p.point s).re*(p.direction s).im+(p.point s).im*(p.direction s).re) := by
  rw [p.projection,acceleration,sub_add_cancel,neg_mul]

theorem acceleration_c : Continuous p.acceleration := by
  have k : Continuous p.curvature := continuous_iff_continuousAt.mpr
    fun x => (p.curvature_d x).continuousAt
  have a : Continuous p.normal := (p.reg.cx.mul ((at_c _).comp p.reg.cθ)).add
    (p.reg.cy.mul ((at_c _).comp p.reg.cθ))
  exact (p.amp_c.neg.mul a).sub ((k.pow 3).div_const _)

end Journey

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.dilation
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.acceleration_c
