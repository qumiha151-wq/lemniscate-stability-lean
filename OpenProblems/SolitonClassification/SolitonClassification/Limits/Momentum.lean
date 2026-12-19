import SolitonClassification.Limits.EffectiveSystem

/-! # The square root of stress cancels the anisotropic projection -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def radius (W : ℝ → ℂ) (t : ℝ) := √‖W t‖
def momentum (W : ℝ → ℂ) (t : ℝ) := W t/(radius W t:ℂ)

variable {W : ℝ → ℂ} {x : ℝ} {V : ℂ}

theorem radius_sq (W : ℝ → ℂ) (t : ℝ) : radius W t^2=‖W t‖ :=
  Real.sq_sqrt (norm_nonneg _)

theorem radius_pos (h : 0<‖W x‖) : 0<radius W x :=
  Real.sqrt_pos.mpr h

theorem axis_unit (h : 0<‖W x‖) : ‖axis W x‖=1 := by
  rw [axis,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,div_self h.ne']

theorem momentum_norm (W : ℝ → ℂ) (t : ℝ) : ‖momentum W t‖=radius W t := by
  rw [momentum,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤radius W t from Real.sqrt_nonneg _),
    ←radius_sq, sq,mul_self_div_self]

theorem radius_d (d : HasDerivAt W V x) (h : 0<‖W x‖) :
    HasDerivAt (radius W) (inner ℝ (W x) V/(2*‖W x‖*radius W x)) x := by
  have w := d.norm_sq.sqrt (sq_pos_of_pos h).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at w
  apply (w.sqrt h.ne').congr_deriv
  have r := radius_pos h
  change _/(2*radius W x)=_
  field_simp

theorem polar (z v : ℂ) :
    (inner ℝ z v:ℂ)=(v*conj z+conj v*z)/2 := by
  have j := Complex.add_conj (v*conj z)
  rw [map_mul,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at j
  rw [Complex.inner,j]
  ring

theorem momentum_d (d : HasDerivAt W V x) (h : 0<‖W x‖) :
    HasDerivAt (momentum W)
      ((3*V-axis W x^2*conj V)/(4*radius W x)) x := by
  have r := Complex.ofReal_ne_zero.mpr (radius_pos h).ne'
  have w := Complex.ofReal_ne_zero.mpr h.ne'
  apply (d.div (radius_d d h).ofReal_comp r).congr_deriv
  have u : (radius W x:ℂ)^2=‖W x‖ := by exact_mod_cast radius_sq W x
  have k := Complex.mul_conj (W x)
  rw [Complex.normSq_eq_norm_sq,Complex.ofReal_pow] at k
  rw [axis,Complex.ofReal_div,polar]
  push_cast
  field_simp
  ring_nf
  simp only [u]
  linear_combination -4*(‖W x‖:ℂ)*V*k

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.radius_d
#print axioms ClosedSimilarity.Limits.momentum_d
