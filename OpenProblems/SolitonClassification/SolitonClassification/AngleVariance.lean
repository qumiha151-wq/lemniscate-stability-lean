import SolitonClassification.ZeroTurnAngleFloor

noncomputable section
open Real Set MeasureTheory
namespace ClosedSimilarity.FullPeriod

/-- The real angle obtained by integrating curvature and subtracting its
average. This fixes the additive constant without fixing the initial point. -/
def centeredAngle (L : ℝ) (k : ℝ → ℝ) (s : ℝ) :=
  (∫ t in (0:ℝ)..s,k t) - (∫ x in (0:ℝ)..L,∫ t in (0:ℝ)..x,k t)/L

/-- Closure and the sharp quadratic supporting line for cosine give the
variance floor. The construction uses the physical tangent and curvature. -/
theorem lift_properties (c : LowBending.ClosedFrenetCurve)
    (zero : (∫s in 0..c.period,c.curvature s)=0) :
    let θ := centeredAngle c.period c.curvature
    (∀ s, HasDerivAt θ (c.curvature s) s) ∧ Function.Periodic θ c.period ∧
    (∫ s in (0:ℝ)..c.period,θ s) = 0 ∧
    (∫ s in (0:ℝ)..c.period,Complex.exp ((θ s:ℂ)*Complex.I)) = 0 ∧
    π^2/4 ≤ c.period⁻¹*(∫ s in (0:ℝ)..c.period,θ s^2) := by
  let L := c.period
  let θ := fun x => ∫s in 0..x,c.curvature s
  let m := (∫s in 0..L,θ s)/L
  let f := fun s => θ s-m
  have lp : 0<L := c.period_pos
  have dt (s : ℝ) : HasDerivAt θ (c.curvature s) s := intervalIntegral.integral_hasDerivAt_right
    (c.curvature_continuous.intervalIntegrable 0 s)
    c.curvature_continuous.stronglyMeasurable.stronglyMeasurableAtFilter c.curvature_continuous.continuousAt
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  have cf : Continuous f := ct.sub continuous_const
  have avg : (∫s in 0..L,f s)=0 := by
    dsimp only [f]
    rw [intervalIntegral.integral_sub (ct.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    dsimp only [m]
    field_simp
    ring
  have per : f L=f 0 := by simp [f,θ,L,zero]
  let T := fun s => Complex.exp ((f s:ℂ)*Complex.I)
  have cT : Continuous T := by dsimp only [T];fun_prop
  let A := Complex.exp ((m:ℂ)*Complex.I)*c.tangent 0
  have an : A≠0 := by
    apply mul_ne_zero (Complex.exp_ne_zero _)
    intro h
    have n:=c.tangent_unit 0
    simp [h] at n
  have rel (s : ℝ) : T s*A=c.tangent s := by
    rw [c.tangent_eq_exp_integral_curvature 0 s]
    dsimp only [T,A,f]
    rw [←mul_assoc,←Complex.exp_add]
    push_cast
    congr 2
    ring
  have tz : (∫s in 0..L,T s)=0 := by
    apply mul_right_cancel₀ an
    rw [zero_mul,←intervalIntegral.integral_mul_const]
    simp_rw [rel]
    exact c.tangent_integral_zero
  have re (s : ℝ) : Complex.reCLM (T s)=Real.cos (f s) := by simp [T,Complex.exp_re,Complex.mul_im]
  have coszero : (∫s in 0..L,Real.cos (f s))=0 := by
    simp_rw [←re]
    rw [ContinuousLinearMap.intervalIntegral_comp_comm _ (cT.intervalIntegrable ..),tz,map_zero]
  have hfloor : (∫_ in 0..L,Real.pi^2/4)≤(∫s in 0..L,f s^2+Real.pi*Real.cos (f s)) :=
    intervalIntegral.integral_mono_on lp.le
      (continuous_const.intervalIntegrable ..)
      (((cf.pow 2).add ((Real.continuous_cos.comp cf).const_mul Real.pi)).intervalIntegrable ..)
      (fun s _=>LowBending.ClosedFrenetCurve.square_add_pi_cos (f s))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_add (f:=fun s=>f s^2) (g:=fun s=>Real.pi*Real.cos (f s))
      ((cf.pow 2).intervalIntegrable ..) (((Real.continuous_cos.comp cf).const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,coszero,mul_zero,add_zero] at hfloor
  have d (s : ℝ) : HasDerivAt f (c.curvature s) s := (dt s).sub_const _
  have periodic : Function.Periodic f L := by
    have diff (s : ℝ) : HasDerivAt (fun t => f (t+L)-f t) 0 s := by
      apply (((d (s+L)).comp s ((hasDerivAt_id' s).add_const L)).sub (d s)).congr_deriv
      rw [show c.curvature (s+L)=c.curvature s from c.curvature_periodic s]
      ring
    intro s
    have e := is_const_of_deriv_eq_zero (fun t => (diff t).differentiableAt)
      (fun t => (diff t).deriv) s 0
    rw [zero_add,per,sub_self] at e
    exact sub_eq_zero.mp e
  refine ⟨d,periodic,avg,tz,?_⟩
  exact (le_inv_mul_iff₀ lp).mpr hfloor

end ClosedSimilarity.FullPeriod
#print axioms ClosedSimilarity.FullPeriod.lift_properties
