import SolitonClassification.Minimum.Equality

/-! # A unit speed curve attaining the threshold -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

theorem clock_pos : 0 < arc (2*π) := by
  simpa only [arc_zero] using arc_strictMono (show 0<2*π by positivity)

theorem clock_step (s : ℝ) : angle (s+arc (2*π))=angle s+2*π := by
  apply arc_strictMono.injective;rw [arc_angle,arc_period,arc_angle]

theorem clock_unit (u : ℝ) : (tangent u).re^2+(tangent u).im^2=1 := by
  have i := Complex.sq_norm (tangent u)
  rw [tangent_unit,Complex.normSq_apply] at i
  linarith only [i]

theorem clock_tx (s : ℝ) : HasDerivAt (fun t => (tangent (angle t)).re)
    (-curvature (angle s)*(tangent (angle s)).im) s := by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (canonical_dtang s)).congr_deriv
  simp [Complex.mul_re,Complex.mul_im]

theorem clock_ty (s : ℝ) : HasDerivAt (fun t => (tangent (angle t)).im)
    (curvature (angle s)*(tangent (angle s)).re) s := by
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (canonical_dtang s)).congr_deriv
  simp [Complex.mul_re,Complex.mul_im]

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

/-- The unscaled Bernoulli curve, at unit speed, starting at the crossing. -/
def lemniscate : ClosedUnitFrenetCurve where
  period := arc (2*π)
  period_pos := clock_pos
  x t := (beta (angle t)).re
  y t := (beta (angle t)).im
  tx t := (tangent (angle t)).re
  ty t := (tangent (angle t)).im
  k t := curvature (angle t)
  v t := BernoulliGeometry.slope (angle t)
  w t := -2/9*curvature (angle t)^3
  dx s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (canonical_dpos s)
  dy s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (canonical_dpos s)
  dtx := clock_tx
  dty := clock_ty
  dk := canonical_dk
  dv := canonical_dv
  continuous_w := ((cont canonical_dk).fun_pow 3).const_mul (-2/9)
  unit s := clock_unit (angle s)
  periodic_x := by intro s;simp only [clock_step,Endpoint.beta_period _]
  periodic_y := by intro s;simp only [clock_step,Endpoint.beta_period _]
  periodic_tx := by intro s;simp only [clock_step,tangent,BernoulliGeometry.phase,root,cos_add_two_pi]
  periodic_ty := by intro s;simp only [clock_step,tangent,BernoulliGeometry.phase,root,cos_add_two_pi]
  periodic_k := by intro s;simp only [clock_step,curvature,height,root,sin_add_two_pi,cos_add_two_pi]
  periodic_v := by intro s;simp only [clock_step,BernoulliGeometry.slope,cos_add_two_pi]

theorem once_lemniscate : Endpoint.Once lemniscate (15/2) 0 0 := by
  refine ⟨0,1,1,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · simp [lemniscate,angle_zero]
  · simp [lemniscate,angle_zero]
  · simp [lemniscate]
  · intro t; simp [position,lemniscate,angle_zero,angle_arc]

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open BernoulliGeometry

theorem support_algebra (h : ℝ) (z : ℂ) :
    -((h:ℂ)*z).re*(Complex.I*z^3).im+((h:ℂ)*z).im*(Complex.I*z^3).re =
      -h*(z.re^2+z.im^2)*(z.re^2-z.im^2) := by
  simp only [pow_succ,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,pow_zero,Complex.one_re,Complex.one_im];ring

theorem direction_squares (t : ℝ) :
    (BernoulliGeometry.phase t).re^2+(BernoulliGeometry.phase t).im^2=1 ∧
    (BernoulliGeometry.phase t).re^2-(BernoulliGeometry.phase t).im^2=height t^2 := by
  simp [BernoulliGeometry.phase,height,-Complex.ofReal_cos,Complex.mul_re,Complex.mul_im]
  constructor <;> field_simp [(root_pos t).ne'] <;>
    linarith only [root_sq t,sin_sq_add_cos_sq t]

theorem support (s : ℝ) : lemniscate.normalSupport s= -height (angle s)^3 := by
  change -(beta (angle s)).re*(tangent (angle s)).im+
    (beta (angle s)).im*(tangent (angle s)).re=_
  obtain ⟨a,b⟩ := direction_squares (angle s)
  rw [beta,tangent,support_algebra,a,b];ring

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open Paired Endpoint Physical BernoulliGeometry

theorem lemniscate_law : Similarity lemniscate (15/2) 0 0 0 := by
  intro s
  rw [lemniscate.positionForce_eq,support]
  simp only [zero_mul,add_zero,sub_zero]
  change -2/9*curvature (angle s)^3+curvature (angle s)^3/2=_
  rw [curvature];ring

theorem lemniscate_product :
    lemniscate.period*bending lemniscate=36*π := once_energy once_lemniscate

theorem lemniscate_not_round : ¬Round lemniscate := by
  intro h;exact separation.ne (h.energy.symm.trans lemniscate_product)

/-- Attainment for an explicit solution of the similarity equation. -/
theorem attainment :
    ∃ C : ClosedUnitFrenetCurve, Similarity C (15/2) 0 0 0 ∧ ¬Round C ∧
      Once C (15/2) 0 0 ∧ C.period*bending C=36*π :=
  ⟨lemniscate,lemniscate_law,lemniscate_not_round,once_lemniscate,lemniscate_product⟩

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.clock_step
#print axioms ClosedSimilarity.Minimum.clock_unit
#print axioms ClosedSimilarity.Minimum.clock_tx
#print axioms ClosedSimilarity.Minimum.clock_ty
#print axioms ClosedSimilarity.Minimum.once_lemniscate
#print axioms ClosedSimilarity.Minimum.support_algebra
#print axioms ClosedSimilarity.Minimum.direction_squares
#print axioms ClosedSimilarity.Minimum.support
#print axioms ClosedSimilarity.Minimum.lemniscate_law
#print axioms ClosedSimilarity.Minimum.attainment
