import Migration.Carrier.WaveFlow.DecayingSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Initial and terminal inverses for exponentially weighted time paths -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

def weight (a : ℝ) (f : Line) (s : ℝ) : ℂ := (Real.exp (a*s):ℂ) * f s

theorem weight_cont (a : ℝ) (f : Line) : Continuous (weight a f) :=
  (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_id'))).mul f.continuous

theorem weight_bound (a : ℝ) (f : Line) (s : ℝ) :
    ‖weight a f s‖ ≤ Real.exp (a*s) * ‖f‖ := by
  rw [weight,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le

theorem weight_int (ha : 0<a) (f : Line) (t : ℝ) :
    IntegrableOn (weight (-a) f) (Ioi t) :=
  ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) t).mul_const ‖f‖).mono'
    (weight_cont _ _).aestronglyMeasurable (.of_forall (weight_bound _ _))

theorem weight_ftc (a : ℝ) (f : Line) (t : ℝ) :
    HasDerivAt (fun y => ∫ s in 0..y, weight a f s) (weight a f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((weight_cont ..).intervalIntegrable ..)
    ((weight_cont ..).stronglyMeasurableAtFilter ..) (weight_cont ..).continuousAt

theorem envelope_deriv (a t : ℝ) :
    HasDerivAt (fun s => (Real.exp (a*s):ℂ)) ((Real.exp (a*t):ℂ) * a) t := by
  simpa using ((hasDerivAt_id' t).const_mul a).exp.ofReal_comp

theorem weight_cancel (a t : ℝ) (f : Line) :
    (Real.exp (a*t):ℂ) * weight (-a) f t = f t := by
  rw [weight,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add,neg_mul,add_neg_cancel,
    Real.exp_zero,Complex.ofReal_one,one_mul]

def tailPath (a : ℝ) (f : Line) (t : ℝ) : ℂ :=
  (Real.exp (a*t):ℂ) * ∫ s in Ioi t, weight (-a) f s

theorem tailPath_bound (ha : 0<a) (f : Line) (t : ℝ) :
    ‖tailPath a f t‖ ≤ a⁻¹ * ‖f‖ := by
  rw [tailPath,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have h := norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) t).mul_const ‖f‖)
    (.of_forall (weight_bound (-a) f))
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos ha),neg_mul,Real.exp_neg]
  field_simp

theorem tailPath_deriv (ha : 0<a) (f : Line) (t : ℝ) :
    HasDerivAt (tailPath a f) ((a:ℂ)*tailPath a f t - f t) t := by
  have d : HasDerivAt (fun y => ∫ s in Ioi y, weight (-a) f s) (-weight (-a) f t) t := by
    have e : (fun y => ∫ s in Ioi y, weight (-a) f s) =
        fun y => (∫ s in Ioi (0:ℝ), weight (-a) f s) - ∫ s in 0..y, weight (-a) f s :=
      funext fun y => eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi
        (weight_int ha f 0) (weight_int ha f y))
    rw [e]
    exact (weight_ftc (-a) f t).const_sub _
  apply ((envelope_deriv a t).mul d).congr_deriv
  rw [mul_neg,weight_cancel,tailPath]
  ring

end

/-! ## Two continuous linear inverses on the half-line -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

def earlyPath (a : ℝ) (f : Line) (t : ℝ) : ℂ :=
  (Real.exp (-a*t):ℂ) * ∫ s in 0..t, weight a f s

theorem earlyPath_deriv (a : ℝ) (f : Line) (t : ℝ) :
    HasDerivAt (earlyPath a f) (f t - (a:ℂ)*earlyPath a f t) t := by
  apply ((envelope_deriv (-a) t).mul (weight_ftc a f t)).congr_deriv
  have h := weight_cancel (-a) t f
  rw [neg_neg] at h
  rw [h,earlyPath,Complex.ofReal_neg]
  ring

theorem earlyPath_bound (ha : 0<a) (f : Line) (ht : 0≤t) :
    ‖earlyPath a f t‖ ≤ a⁻¹ * ‖f‖ := by
  have e : (∫ s in 0..t, Real.exp (a*s)) = (Real.exp (a*t)-1)/a := by
    have d (s : ℝ) : HasDerivAt (fun y => Real.exp (a*y)/a) (Real.exp (a*s)) s := by
      apply (((hasDerivAt_id' s).const_mul a).exp.div_const a).congr_deriv
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
      (Continuous.intervalIntegrable (by fun_prop) _ _),mul_zero,Real.exp_zero,sub_div]
  have b := intervalIntegral.norm_integral_le_of_norm_le
    (g:=fun s => Real.exp (a*s)*‖f‖) (μ:=volume) ht
    (.of_forall fun s _ => weight_bound a f s) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [earlyPath,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans ?_
  rw [intervalIntegral.integral_mul_const,e,neg_mul,Real.exp_neg]
  apply le_trans (b:= (Real.exp (a*t))⁻¹ * (Real.exp (a*t)/a * ‖f‖))
  · gcongr
    exact sub_le_self _ zero_le_one
  exact le_of_eq (by field_simp)

def pathMap (T : Line → ℝ → ℂ) (ha : 0 < a)
    (hc : ∀ f, Continuous (T f)) (hb : ∀ f t, ‖T f t‖ ≤ a⁻¹ * ‖f‖)
    (hp : ∀ f g t, T (f+g) t = T f t + T g t)
    (hs : ∀ (c : ℝ) f t, T (c • f) t = c • T f t) : Line →L[ℝ] Line :=
  let L : Line →ₗ[ℝ] Line :=
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup (T f) (hc f) _ (hb f)
      map_add' := fun f g => BoundedContinuousFunction.ext (hp f g)
      map_smul' := fun c f => BoundedContinuousFunction.ext (hs c f) }
  L.mkContinuous (a⁻¹) fun f => (BoundedContinuousFunction.norm_le (by positivity)).mpr (hb f)

def future (a : ℝ) (ha : 0<a) : Line →L[ℝ] Line :=
  pathMap (tailPath a) ha (fun f => continuous_iff_continuousAt.mpr fun t =>
    (tailPath_deriv ha f t).continuousAt) (tailPath_bound ha)
    (by
      intro f g t
      have h : weight (-a) (f+g) = fun s => weight (-a) f s + weight (-a) g s := by
        ext1 s
        simp only [weight,BoundedContinuousFunction.add_apply,mul_add]
      rw [tailPath,tailPath,tailPath,h,integral_add (weight_int ha f t) (weight_int ha g t),mul_add])
    (by
      intro c f t
      have h : weight (-a) (c • f) = fun s => c • weight (-a) f s := by
        ext1 s
        simp only [weight,BoundedContinuousFunction.smul_apply,mul_smul_comm]
      rw [tailPath,tailPath,h,integral_smul,mul_smul_comm])

def past (a : ℝ) (ha : 0<a) : Line →L[ℝ] Line :=
  pathMap (fun f t => earlyPath a f (max t 0)) ha
    (fun f => (continuous_iff_continuousAt.mpr
      (fun t => (earlyPath_deriv a f t).continuousAt)).comp (continuous_id'.max continuous_const))
    (fun f t => earlyPath_bound ha f (le_max_right t 0))
    (by
      intro f g t
      have h : weight a (f+g) = fun s => weight a f s + weight a g s := by
        ext1 s
        simp only [weight,BoundedContinuousFunction.add_apply,mul_add]
      simp only [earlyPath,h,intervalIntegral.integral_add
        ((weight_cont _ f).intervalIntegrable ..) ((weight_cont _ g).intervalIntegrable ..),mul_add])
    (by
      intro c f t
      have h : weight a (c • f) = fun s => c • weight a f s := by
        ext1 s
        simp only [weight,BoundedContinuousFunction.smul_apply,mul_smul_comm]
      simp only [earlyPath,h,intervalIntegral.integral_smul,mul_smul_comm])

end

/-! ## Initial and terminal conditions of the resolvents -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

theorem future_bound (ha : 0<a) (f : Line) : ‖future a ha f‖ ≤ a⁻¹*‖f‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).mpr (tailPath_bound ha f)

theorem past_bound (ha : 0<a) (f : Line) : ‖past a ha f‖ ≤ a⁻¹*‖f‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t =>
    earlyPath_bound ha f (le_max_right t 0)

theorem future_deriv (ha : 0<a) (f : Line) (t : ℝ) :
    HasDerivAt (fun s => future a ha f s) ((a:ℂ) * future a ha f t - f t) t :=
  tailPath_deriv ha f t

theorem past_zero (ha : 0<a) (f : Line) : past a ha f 0 = 0 := by
  change earlyPath a f (max 0 0) = 0
  simp [earlyPath]

theorem past_deriv (ha : 0<a) (f : Line) (ht : 0<t) :
    HasDerivAt (fun s => past a ha f s) (f t - (a:ℂ) * past a ha f t) t := by
  change HasDerivAt (fun s => earlyPath a f (max s 0)) (f t - (a:ℂ)*earlyPath a f (max t 0)) t
  rw [max_eq_left ht.le]
  apply (earlyPath_deriv a f t).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [max_eq_left (le_of_lt hs)]

theorem future_value (ha : 0<a) (f : Line) :
    future a ha f 0 = ∫ s in Ioi (0:ℝ), (Real.exp (-a*s):ℂ) * f s := by
  change tailPath a f 0 = _
  simp [tailPath,weight]

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.tailPath_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.tailPath_deriv
#print axioms MigrationGeometry.Carrier.WaveFlow.earlyPath_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.past
#print axioms MigrationGeometry.Carrier.WaveFlow.future
#print axioms MigrationGeometry.Carrier.WaveFlow.future_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.past_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.future_deriv
#print axioms MigrationGeometry.Carrier.WaveFlow.past_deriv
#print axioms MigrationGeometry.Carrier.WaveFlow.past_zero
#print axioms MigrationGeometry.Carrier.WaveFlow.future_value
