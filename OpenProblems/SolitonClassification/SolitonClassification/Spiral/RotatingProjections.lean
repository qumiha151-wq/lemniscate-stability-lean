import SolitonClassification.Spiral.MovingStressFrame

/-! # Stress coordinates and exact rates for the driven trajectory -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

def mag (z : Vector4) := Real.sqrt ((z 0^2/2)^2+z 1^2)
def root (z : Vector4) := Real.sqrt (mag z)
def rad (z : Vector4) := z 0^2/2*z 3+z 1*z 2
def side (z : Vector4) := z 0^2/2*z 2-z 1*z 3
def drop (z : Vector4) := -rad z
def lengthSq (z : Vector4) := z 2^2+z 3^2

def shape (z : Vector4) := z 0/root z
def slope (z : Vector4) := z 1/mag z
def along (z : Vector4) := rad z/mag z
def across (z : Vector4) := side z/mag z
def impact (z : Vector4) := root z*across z
def drift (z : Vector4) := root z*(shape z^2/2)

theorem mag0 (z : Vector4) : 0≤mag z := Real.sqrt_nonneg _
theorem mag_sq (z : Vector4) : mag z^2=(z 0^2/2)^2+z 1^2 := Real.sq_sqrt (by positivity)
theorem root_sq (z : Vector4) : root z^2=mag z := Real.sq_sqrt (mag0 z)

theorem frame_sq (z : Vector4) : rad z^2+side z^2=mag z^2*lengthSq z := by
  rw [mag_sq]
  unfold rad side lengthSq
  ring

theorem mag_c : Continuous mag := by unfold mag; fun_prop
theorem root_c : Continuous root := mag_c.sqrt
theorem rad_c : Continuous rad := by unfold rad; fun_prop
theorem side_c : Continuous side := by unfold side; fun_prop
theorem drop_c : Continuous drop := rad_c.neg
theorem length_c : Continuous lengthSq := by unfold lengthSq; fun_prop

theorem impact_c (p : 0<mag z) : ContinuousAt impact z :=
  root_c.continuousAt.mul (side_c.continuousAt.div mag_c.continuousAt p.ne')

theorem drift_c (p : 0<mag z) : ContinuousAt drift z := by
  have k : 0<root z := Real.sqrt_pos.mpr p
  exact root_c.continuousAt.mul ((((continuous_apply 0).continuousAt.div
    root_c.continuousAt k.ne').pow 2).div_const _)

end Frame

end

/-! ## Oscillator and frame identities on the positive stress set -/

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable (p : 0<mag z)
include p

theorem positive : 0<root z := Real.sqrt_pos.mpr p
theorem k_eq : z 0 = root z*shape z := (mul_div_cancel₀ _ (positive p).ne').symm
theorem v_eq : z 1 = mag z*slope z := (mul_div_cancel₀ _ p.ne').symm
theorem rad_eq : rad z=mag z*along z := (mul_div_cancel₀ _ p.ne').symm
theorem side_eq : side z=mag z*across z := (mul_div_cancel₀ _ p.ne').symm

theorem osc : (shape z^2/2)^2+slope z^2=1 := by
  have e := mag_sq z
  rw [k_eq p,v_eq p,←root_sq] at e
  apply mul_right_cancel₀ (pow_ne_zero 4 (positive p).ne')
  linear_combination -e

theorem norm_sq : along z^2+across z^2=lengthSq z := by
  have e := frame_sq z
  rw [rad_eq p,side_eq p] at e
  apply mul_right_cancel₀ (pow_ne_zero 2 p.ne')
  linear_combination e

theorem along_eq : along z=shape z^2/2*z 3+slope z*z 2 := by
  have h := rad_eq p
  unfold rad at h
  rw [k_eq p,v_eq p,←root_sq] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (positive p).ne')
  linear_combination -h

theorem across_eq : across z=shape z^2/2*z 2-slope z*z 3 := by
  have h := side_eq p
  unfold side at h
  rw [k_eq p,v_eq p,←root_sq] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (positive p).ne')
  linear_combination -h

theorem normal : slope z*along z+shape z^2/2*across z=z 2 := by
  rw [along_eq p,across_eq p]
  linear_combination z 2*osc p

theorem tangent : shape z^2/2*along z-slope z*across z=z 3 := by
  rw [along_eq p,across_eq p]
  linear_combination z 3*osc p

end Frame

end

/-! ## Unnormalized projection rates for the true two-parameter motion -/

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable (e : Solves (driven a (a*b)) w)
include e

theorem dk (s : ℝ) : HasDerivAt (fun t => w t 0) (w s 1) s := hasDerivAt_pi.mp (e s) 0
theorem dv (s : ℝ) : HasDerivAt (fun t => w t 1) (-(w s 0)^3/2-w s 2) s :=
  hasDerivAt_pi.mp (e s) 1
theorem dp (s : ℝ) : HasDerivAt (fun t => w t 2) (a*b-w s 0*w s 3) s :=
  hasDerivAt_pi.mp (e s) 2
theorem dq (s : ℝ) : HasDerivAt (fun t => w t 3) (a+w s 0*w s 2) s :=
  hasDerivAt_pi.mp (e s) 3

theorem dRad (s : ℝ) :
    HasDerivAt (fun t => rad (w t)) (-(w s 2)^2+a*((w s 0)^2/2+b*w s 1)) s := by
  apply (((((dk e s).pow 2).div_const 2).mul (dq e s)).add
    ((dv e s).mul (dp e s))).congr_deriv
  simp
  ring

theorem dSide (s : ℝ) :
    HasDerivAt (fun t => side (w t)) (w s 2*w s 3+a*(b*((w s 0)^2/2)-w s 1)) s := by
  apply (((((dk e s).pow 2).div_const 2).mul (dp e s)).sub
    ((dv e s).mul (dq e s))).congr_deriv
  simp
  ring

theorem dSquare (s : ℝ) :
    HasDerivAt (fun t => mag (w t)^2) (-2*w s 2*w s 1) s := by
  simp_rw [mag_sq]
  apply (((((dk e s).pow 2).div_const 2).pow 2).add ((dv e s).pow 2)).congr_deriv
  simp
  ring

theorem dMag (p : 0<mag (w s)) :
    HasDerivAt (fun t => mag (w t)) (-w s 2*slope (w s)) s := by
  have h := dSquare e s
  simp_rw [mag_sq] at h
  have i := sq_pos_of_pos p
  rw [mag_sq] at i
  apply (h.sqrt i.ne').congr_deriv
  change -2*w s 2*w s 1/(2*mag (w s))=_
  unfold slope
  field_simp

theorem dRoot (p : 0<mag (w s)) :
    HasDerivAt (fun t => root (w t)) (-w s 2*slope (w s)/(2*root (w s))) s :=
  (dMag e p).sqrt p.ne'

end Frame

end

/-! ## Exact normalized equations in fast time without a phase lift -/

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable (e : Solves (driven a (a*b)) w)
include e

theorem moving (p : 0<mag (w s)) :
    Moving s (a*longitudinal (shape (w s)) (slope (w s)) b)
      (a*lateral (shape (w s)) (slope (w s)) b)
      (fun t => root (w t)) (fun t => shape (w t)) (fun t => slope (w t))
      (fun t => along (w t)) (fun t => across (w t)) := by
  have i := positive p
  refine ⟨i,osc p,?_,?_,?_,?_,?_⟩
  · rw [normal p]
    exact dRoot e p
  · rw [normal p]
    apply ((dk e s).div (dRoot e p) i.ne').congr_deriv
    rw [v_eq p,k_eq p,←root_sq]
    field_simp
    ring
  · rw [normal p]
    apply ((dv e s).div (dMag e p) p.ne').congr_deriv
    rw [v_eq p,k_eq p,←root_sq]
    field_simp
    linear_combination 4*w s 2*osc p
  · rw [normal p]
    apply ((dRad e s).div (dMag e p) p.ne').congr_deriv
    unfold longitudinal
    rw [rad_eq p,v_eq p,k_eq p,←root_sq]
    field_simp
    linear_combination 2*w s 2*normal p
  · rw [normal p]
    apply ((dSide e s).div (dMag e p) p.ne').congr_deriv
    unfold lateral
    rw [side_eq p,v_eq p,k_eq p,←root_sq]
    field_simp
    linear_combination -2*w s 2*tangent p
end Frame

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Frame.frame_sq
#print axioms ClosedSimilarity.Limits.Spiral.Frame.impact_c
#print axioms ClosedSimilarity.Limits.Spiral.Frame.osc
#print axioms ClosedSimilarity.Limits.Spiral.Frame.norm_sq
#print axioms ClosedSimilarity.Limits.Spiral.Frame.normal
#print axioms ClosedSimilarity.Limits.Spiral.Frame.tangent
#print axioms ClosedSimilarity.Limits.Spiral.Frame.dRad
#print axioms ClosedSimilarity.Limits.Spiral.Frame.dSide
#print axioms ClosedSimilarity.Limits.Spiral.Frame.dMag
#print axioms ClosedSimilarity.Limits.Spiral.Frame.moving
