import SolitonClassification.LowBendingRate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve

/-- The global supporting line to cosine as a function of its squared angle. -/
theorem square_add_pi_cos (x : ℝ) : Real.pi^2/4 ≤ x^2+Real.pi*Real.cos x := by
  suffices aux : ∀ y : ℝ, 0≤y → Real.pi^2/4 ≤ y^2+Real.pi*Real.cos y by
    simpa only [sq_abs,Real.cos_abs] using aux |x| (abs_nonneg x)
  intro y hy
  by_cases h : Real.pi/2≤y
  · let t := y-Real.pi/2
    have ht : 0≤t := sub_nonneg.mpr h
    have eq : Real.sin t= -Real.cos y := by simp [t,Real.sin_sub]
    have s := Real.sin_le ht
    rw [eq] at s
    dsimp only [t] at s
    nlinarith only [mul_le_mul_of_nonneg_left s Real.pi_pos.le,sq_nonneg (y-Real.pi/2)]
  · let t := Real.pi/2-y
    have ht : 0≤t := by dsimp [t];linarith
    have eq : Real.sin t=Real.cos y := by simp [t,Real.sin_sub]
    have s := Real.sin_ge_sub_cube ht
    rw [eq] at s
    have ht' : t≤Real.pi/2 := by dsimp [t];linarith
    have pi2 : Real.pi^2<12 := by
      have h1 := Real.pi_lt_d2
      nlinarith only [mul_pos (sub_pos.mpr h1) (show 0<3.15+Real.pi by positivity)]
    have bound : 0≤6-Real.pi*t := by nlinarith only [pi2,mul_le_mul_of_nonneg_left ht' Real.pi_pos.le]
    have err := mul_nonneg (sq_nonneg t) bound
    have core : Real.pi^2/4≤(Real.pi/2-t)^2+Real.pi*Real.cos y := by
      nlinarith only [err,mul_le_mul_of_nonneg_left s Real.pi_pos.le]
    convert core using 1
    dsimp [t]
    ring

/-- Any zero-turn closed Frenet curve has normalized bending at least π⁴. -/
theorem zero_turn_pi_fourth (c : ClosedFrenetCurve)
    (zero : (∫s in 0..c.period,c.curvature s)=0) : Real.pi^4≤2*c.energy*c.period := by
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
  have w := periodic_wirtinger lp (fun s=>(f s:ℂ)) (fun s=>(c.curvature s:ℂ))
    (by rw [per]) (fun s=>((dt s).sub_const m).ofReal_comp)
    (Complex.continuous_ofReal.comp c.curvature_continuous) (by rw [intervalIntegral.integral_ofReal,avg];simp)
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at w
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
      (fun s _=>square_add_pi_cos (f s))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_add (f:=fun s=>f s^2) (g:=fun s=>Real.pi*Real.cos (f s))
      ((cf.pow 2).intervalIntegrable ..) (((Real.continuous_cos.comp cf).const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,coszero,mul_zero,add_zero] at hfloor
  have b : (∫s in 0..L,c.curvature s^2)=2*c.energy := by unfold energy;ring
  rw [b] at w
  apply le_of_mul_le_mul_left (a:=L) _ lp
  change L*Real.pi^4≤L*(2*c.energy*L)
  linarith only [mul_le_mul_of_nonneg_left hfloor (sq_nonneg (2*Real.pi)),w]

end ClosedSimilarity.LowBending.ClosedFrenetCurve
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.zero_turn_pi_fourth
