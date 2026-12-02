import LengthGrowth.ActualFlow.StripForceWindow

noncomputable section
open Set Complex MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

theorem curvature_sq_le_stress (s:ℝ) : c.curvature s^2 ≤ 2*‖c.stress s‖ := by
  have h:=c.stress_norm_sq s
  by_contra! no
  have big:=mul_self_lt_mul_self (by positivity : 0≤2*‖c.stress s‖) no
  nlinarith only [h,big,sq_nonneg (c.curvature₁ s)]

theorem local_stress_components {m s:ℝ} (mp : 0<m) (cap : ‖c.stress s‖≤2*m^2) :
    |c.curvature s|≤2*m ∧ |c.curvature₁ s|≤2*m^2 := by
  have h:=c.curvature_sq_le_stress s
  have hs:=c.stress_norm_sq s
  have hi:=sq_le_sq₀ (norm_nonneg (c.stress s)) (by positivity : 0≤2*m^2)
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*m)).mp
    rw [sq_abs]
    nlinarith only [h,cap]
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*m^2)).mp
    rw [sq_abs]
    nlinarith only [hs,hi.mpr cap,pow_nonneg (sq_nonneg (c.curvature s)) 2]

theorem local_bending_on_stress_arc {a m:ℝ} (mpos : 0<m) (size : 1≤20*m)
    (window : ∀s∈Icc a (a+65536), m^2/2≤‖c.stress s‖ ∧ ‖c.stress s‖≤2*m^2)
    (budget : (∫s in a..a+65536,|c.force s|)≤m^2/4096) :
    2048*m^2 ≤ ∫s in a..a+65536,c.curvature s^2/2 := by
  let b := a+65536
  have ab : a≤b := by dsimp [b];linarith
  let k:=c.curvature
  let p:=c.curvature₁
  let V:=fun s=>p s^2+k s*c.curvature₂ s
  have derivV (s:ℝ) : HasDerivAt (fun s=>k s*p s) (V s) s := by
    simpa only [k,p,V,pow_two] using (c.curvature_deriv s).fun_mul (c.curvature₁_deriv s)
  have cv : Continuous V := (c.curvature₁_continuous.pow 2).add (c.curvature_continuous.mul c.curvature₂_continuous)
  have ub (s:ℝ) (hs:s∈Icc a b) : |k s|≤2*m ∧ |p s|≤2*m^2 :=
    c.local_stress_components mpos (window s hs).2
  have bd (s:ℝ) (hs:s∈Icc a b) : |k s*p s|≤4*m^3 := by
    rw [abs_mul]
    have h:=mul_le_mul (ub s hs).1 (ub s hs).2 (abs_nonneg _) (by positivity)
    nlinarith only [h]
  have est (s:ℝ) (hs:s∈Icc a b) : m^4/4 ≤ V s + (2*m)*|c.force s| + (6*m^2)*(k s^2/2) := by
    have lo:=pow_le_pow_left₀ (by positivity : 0≤m^2/2) (window s hs).1 2
    have kcap:=pow_le_pow_left₀ (abs_nonneg _) (ub s hs).1 2
    rw [sq_abs] at kcap
    have high:=mul_le_mul_of_nonneg_right kcap (sq_nonneg (k s))
    have mixed:=neg_abs_le (k s*c.force s)
    rw [abs_mul] at mixed
    have mx:=mul_le_mul_of_nonneg_right (ub s hs).1 (abs_nonneg (c.force s))
    have stress:=c.stress_norm_sq s
    change ‖c.stress s‖^2=(p s)^2+k s^4/4 at stress
    have f : c.force s=c.curvature₂ s+k s^3/2 := rfl
    have vir : V s=‖c.stress s‖^2+k s*c.force s-3/4*k s^4 := by
      rw [f,stress]
      dsimp [V]
      ring
    linarith only [show m^4/4≤‖c.stress s‖^2 by nlinarith only [lo],
      vir,show k s^4≤4*m^2*k s^2 by nlinarith only [high],mixed,mx]
  have cB : Continuous (fun s=>k s^2/2) := (c.curvature_continuous.pow 2).div_const 2
  have cF := c.force_continuous.abs.const_mul (2*m)
  have cK := cB.const_mul (6*m^2)
  have h:=intervalIntegral.integral_mono_on (μ:=volume) ab intervalIntegrable_const
    (((cv.add cF).add cK).intervalIntegrable a b) est
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add (f:=fun s=>V s+2*m*|c.force s|) ((cv.add cF).intervalIntegrable _ _) (cK.intervalIntegrable _ _),
    intervalIntegral.integral_add (cv.intervalIntegrable _ _) (cF.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>derivV s) (cv.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at h
  have endA:=bd a ⟨le_rfl,ab⟩
  have endB:=bd b ⟨ab,le_rfl⟩
  have hiB:=(abs_le.mp endB).2
  have d:=mul_le_mul_of_nonneg_left budget (by positivity : 0≤2*m)
  have paid:=mul_le_mul_of_nonneg_right size (pow_nonneg mpos.le 3)
  apply (le_of_mul_le_mul_left (a:=(6*m^2)) _ (by positivity))
  dsimp only [b] at h hiB ⊢
  nlinarith only [h,(abs_le.mp endA).1,hiB,d,paid]

end LengthGrowth.ClosedFrenetCurve
