import SolitonClassification.Limits.ArcCorrector
import SolitonClassification.Limits.BendingDensity
import SolitonClassification.Limits.SpatialBound

/-! # Every returning arc has small stress flux and a nontrivial tangent change -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Motion
variable (z : Motion) {t : ℝ}


theorem projected (v : ℂ) (x : ℝ) :
    HasDerivAt (fun y => inner ℝ (z.Y y) v) (inner ℝ (z.T x) v) x := by
  simpa only [inner_zero_right,zero_add] using
    (z.dY x).inner ℝ (hasDerivAt_const x v)

theorem return_flux {C s : ℝ} (h : Sized C z) (j : 1≤C)
    (l : s<t) (b : z.Y t=z.Y s) :
    (∫ x in s..t, z.density x) ≤ C*(t-s)^2 := by
  let f (x : ℝ) := z.primitive x-inner ℝ (z.Y x) (z.W s)
  have c : 0<C := zero_lt_one.trans_le j
  have k : increment f s t (C*(t-s)*(t-s)) := by
    apply derivative_increment l.le
    intro x i
    refine ⟨_,(z.primitive_d x).sub (z.projected _ x),?_⟩
    rw [←Real.norm_eq_abs]
    refine (z.approx _ _).trans ?_
    have m : dist (z.W x) (z.W s)≤C*dist x s := (le_max_right _ _).trans (h.lip j x s)
    rw [dist_eq_norm_sub,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr i.1)] at m
    exact m.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right i.2 _) c.le)
  simp only [increment,f,b,sub_sub_sub_cancel_right] at k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => z.primitive_d x) (z.density_c.intervalIntegrable _ _)]
  exact (abs_le.mp k).2.trans_eq (by ring)

theorem tangent_change {s : ℝ} (l : s<t) (b : z.Y t=z.Y s) :
    1 ≤ z.h*(∫ x in s..t, |z.K x|) := by
  obtain ⟨x,i,m⟩ := exists_hasDerivAt_eq_zero
    (f:=fun y => inner ℝ (z.Y y) (z.T s)) (f':=fun y => inner ℝ (z.T y) (z.T s)) l
    (fun y _ => (z.projected _ y).continuousAt.continuousWithinAt)
    (by rw [b]) (fun y _ => z.projected _ y)
  let D (y : ℝ) := (z.h:ℂ)*z.K y*Complex.I*z.T y
  have c : Continuous D :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp z.K_c)).mul continuous_const).mul z.T_c
  have k := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=D) i.1.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => z.dT y) (c.intervalIntegrable _ _)] at k
  have e (y : ℝ) : ‖D y‖=z.h * |z.K y| := by
    simp only [D,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos z.hp,
      Complex.norm_I,z.unit,mul_one]
  simp_rw [e,intervalIntegral.integral_const_mul] at k
  have r := abs_real_inner_le_norm (z.T x-z.T s) (z.T s)
  rw [inner_sub_left,m,real_inner_self_eq_norm_sq,z.unit,one_pow,zero_sub,abs_neg,abs_one,mul_one] at r
  exact (r.trans k).trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl i.1.le i.2.le
      (Eventually.of_forall fun _ => abs_nonneg _) (z.K_c.abs.intervalIntegrable _ _)) z.hp.le)

end Motion

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Motion.return_flux
#print axioms ClosedSimilarity.Limits.Motion.tangent_change
