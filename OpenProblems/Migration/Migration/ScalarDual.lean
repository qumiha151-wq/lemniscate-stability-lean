import Migration.ScalarRates
import Migration.ScalarAnchor

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Centered primitive of the tangent after removal of its mean. -/
def centeredPrimitive (f : ℝ → ℝ) (x : ℝ) : ℂ := flatPrimitive f x - meanOffset f

variable {f : ℝ → ℝ}

theorem centeredPrimitive_deriv (cf : Continuous f) (x : ℝ) :
    HasDerivAt (centeredPrimitive f)
      (direction (f x) - meanX (fun t => direction (f t))) x := by
  have ct : Continuous (fun t => direction (f t)) :=
    ((Complex.continuous_ofReal.comp cf).mul continuous_const).cexp
  have d := intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable 0 x)
    ct.stronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt
  apply ((d.sub ((hasDerivAt_id' x).ofReal_comp.mul_const
    ((period:ℂ)⁻¹ * ∫ u in (0:ℝ)..period, direction (f u)))).sub_const (meanOffset f)).congr_deriv
  simp only [meanX,Complex.ofReal_one,one_mul,div_eq_inv_mul]

theorem centeredPrimitive_edge (f : ℝ → ℝ) :
    centeredPrimitive f period = centeredPrimitive f 0 := by
  simp only [centeredPrimitive,flatPrimitive,intervalIntegral.integral_same,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr period_pos.ne'),
    Complex.ofReal_zero,zero_mul,sub_self]

theorem centeredPrimitive_integral (cf : Continuous f) :
    (∫ x in (0:ℝ)..period, centeredPrimitive f x) = 0 := by
  have ct : Continuous (fun t => direction (f t)) :=
    ((Complex.continuous_ofReal.comp cf).mul continuous_const).cexp
  have cp : Continuous (fun x => ∫ t in (0:ℝ)..x, direction (f t)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable 0 x)
        ct.stronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt).continuousAt
  have co : Continuous (flatPrimitive f) :=
    cp.sub (Complex.continuous_ofReal.mul continuous_const)
  unfold centeredPrimitive meanOffset
  rw [intervalIntegral.integral_sub (co.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,Complex.real_smul,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr period_pos.ne'),sub_self]

private theorem stress_zero (sm : ContDiff ℝ ∞ f) :
    (∫ x in (0:ℝ)..period,
      ((integralStress f x - average (integralStress f) : ℝ) : ℂ)) = 0 := by
  have c : Continuous (fun x => integralStress f x - average (integralStress f)) :=
    (integralStress_cont sm).sub continuous_const
  have eq := Complex.ofRealCLM.intervalIntegral_comp_comm (μ:=volume) (a:=0) (b:=period)
    (c.intervalIntegrable ..)
  rw [intervalIntegral.integral_sub ((integralStress_cont sm).intervalIntegrable ..)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,average,
    mul_div_cancel₀ _ period_pos.ne',sub_self,map_zero] at eq
  exact eq

private theorem dual_balance {A B C Z K X : ℝ → ℂ} {α β : ℂ}
    (ca : Continuous A) (cb : Continuous B) (cc : Continuous C)
    (cz : Continuous Z) (ck : Continuous K)
    (z : (∫ x in (0:ℝ)..period, Z x) = 0) (k : (∫ x in (0:ℝ)..period, K x) = 0)
    (d : ∀ x, HasDerivAt X (A x + B x - C x - (α * Z x + β * K x)) x)
    (seam : X period = X 0) :
    meanX B = -meanX A + meanX C := by
  have c₁ : Continuous (fun x => A x + B x) := ca.add cb
  have c₂ : Continuous (fun x => A x + B x - C x) := c₁.sub cc
  have c₃ : Continuous (fun x => α * Z x + β * K x) := (cz.const_mul α).add (ck.const_mul β)
  have ct : Continuous (fun x => A x + B x - C x - (α * Z x + β * K x)) := c₂.sub c₃
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=period)
    (fun x _ => d x) (ct.intervalIntegrable ..)
  rw [seam,sub_self,intervalIntegral.integral_sub (c₂.intervalIntegrable ..) (c₃.intervalIntegrable ..),
    intervalIntegral.integral_sub (c₁.intervalIntegrable ..) (cc.intervalIntegrable ..),
    intervalIntegral.integral_add (ca.intervalIntegrable ..) (cb.intervalIntegrable ..),
    intervalIntegral.integral_add ((cz.const_mul α).intervalIntegrable ..)
      ((ck.const_mul β).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,z,k,mul_zero,mul_zero,
    add_zero,sub_zero,sub_eq_zero] at h
  unfold meanX
  rw [←h]
  ring

/-- Transfer the spatial derivative from the centered stress primitive
to the tangent primitive and from half the squared slope to the tangent. -/
theorem centerRate_dual (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) :
    centerRate f =
      -meanX (fun x => (stress f x : ℂ) * centeredPrimitive f x) +
        meanX (fun x => (((iteratedDeriv 1 f x)^2/2 : ℝ) : ℂ) *
          (Complex.I * direction (f x) * ((iteratedDeriv 1 f x : ℝ) : ℂ))) := by
  let K := fun x => ((integralStress f x - average (integralStress f) : ℝ) : ℂ)
  let V := fun x => (((iteratedDeriv 1 f x)^2/2 : ℝ) : ℂ)
  let T := fun x => direction (f x)
  let Z := centeredPrimitive f
  let X := fun x => K x * Z x - V x * T x
  have t : Continuous T :=
    ((Complex.continuous_ofReal.comp sm.continuous).mul continuous_const).cexp
  have z : Continuous Z :=
    continuous_iff_continuousAt.mpr (fun x => (centeredPrimitive_deriv sm.continuous x).continuousAt)
  have k : Continuous K :=
    Complex.continuous_ofReal.comp ((integralStress_cont sm).sub continuous_const)
  have u : Continuous (scalarU f) :=
    continuous_iff_continuousAt.mpr fun x => (scalarU_deriv sm x).continuousAt
  have v := smooth_jet sm 1
  have ca : Continuous (fun x => (stress f x : ℂ)*Z x) :=
    (Complex.continuous_ofReal.comp (continuous_stress (sm.of_le (by decide)))).mul z
  have cb : Continuous (fun x => (scalarU f x : ℂ)*T x) :=
    (Complex.continuous_ofReal.comp u).mul t
  have cc : Continuous (fun x => V x * (Complex.I * T x * ((iteratedDeriv 1 f x : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.comp ((v.pow 2).div_const 2)).mul
      ((continuous_const.mul t).mul (Complex.continuous_ofReal.comp v))
  refine dual_balance (X := X) (α := (logRate f : ℂ)) (β := meanX T)
    ca cb cc z k (centeredPrimitive_integral sm.continuous) (stress_zero sm) ?_ ?_
  · intro x
    have dK := ((integralStress_deriv sm x).sub_const (average (integralStress f))).ofReal_comp
    have dZ := centeredPrimitive_deriv sm.continuous x
    have dV := (((diff_jet sm 1 x).pow 2).div_const 2).ofReal_comp
    have dT := direction_rate (show HasDerivAt f (iteratedDeriv 1 f x) x by
      simpa only [iteratedDeriv_zero] using diff_jet sm 0 x)
    apply ((dK.mul dZ).sub (dV.mul dT)).congr_deriv
    simp only [K,Z,T,scalarU,tangentRate,logRate,Pi.pow_apply,Complex.ofReal_sub,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,Nat.reduceSub,Nat.reduceAdd]
    push_cast
    ring
  · have start : f period = f 0 := by simpa only [zero_add] using per 0
    have same : integralStress f period = integralStress f 0 := by
      have c := continuous_stress (sm.of_le (by decide))
      unfold integralStress
      rw [intervalIntegral.integral_same,intervalIntegral.integral_sub (c.intervalIntegrable ..)
        intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,average,
        mul_div_cancel₀ _ period_pos.ne',sub_self]
    simp only [X,K,Z,T,V,centeredPrimitive_edge,same,jet_edge per,start]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.centeredPrimitive_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.centeredPrimitive_integral
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.centerRate_dual

