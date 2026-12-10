import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import SolitonClassification.NashAllTurnsRigidity

noncomputable section
open Set MeasureTheory
namespace ClosedSimilarity.ZeroTurnCalibration

/-- The half-angle variable removes the square root at the turning point.
The new denominator stays positive for every real argument when a < π. -/
theorem half_angle_substitution {a : ℝ} (ha : 0 < a) (hp : a < Real.pi) :
    let m := Real.sin (a/2)^2
    (∫ u in 0..a, Real.sqrt (Real.cos u-Real.cos a)) =
      (2*Real.sqrt 2*m) * ∫ x in 0..Real.pi/2,
        Real.cos x^2/Real.sqrt (1-m*Real.sin x^2) := by
  dsimp only
  let k := Real.sin (a/2)
  have hk : 0 < k := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hk1 : k < 1 := by
    rw [←Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos],by linarith⟩
      ⟨by linarith [Real.pi_pos],le_rfl⟩ (by linarith)
  have sinbounds (x : ℝ) : -1 < k*Real.sin x ∧ k*Real.sin x < 1 := by
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin x) hk.le,hk1]
    · exact (mul_le_of_le_one_right hk.le (Real.sin_le_one x)).trans_lt hk1
  have rad (x : ℝ) : 0 < 1-(k*Real.sin x)^2 := by
    obtain ⟨lo,hi⟩ := sinbounds x
    nlinarith only [mul_pos (sub_pos.mpr hi) (show 0<k*Real.sin x+1 by linarith)]
  let f := fun x => 2*Real.arcsin (k*Real.sin x)
  let v := fun x => 2*((1/Real.sqrt (1-(k*Real.sin x)^2))*(k*Real.cos x))
  let g := fun u => Real.sqrt (Real.cos u-Real.cos a)
  have df (x : ℝ) : HasDerivAt f (v x) x := by
    obtain ⟨lo,hi⟩ := sinbounds x
    have inv : HasDerivAt Real.arcsin (1/Real.sqrt (1-(k*Real.sin x)^2)) (k*Real.sin x) := by
      rw [←Real.cos_arcsin,one_div]
      have nz : Real.cos (Real.arcsin (k*Real.sin x)) ≠ 0 := by
        rw [Real.cos_arcsin]
        exact (Real.sqrt_pos.mpr (rad x)).ne'
      exact (Real.sinPartialHomeomorph.hasStrictDerivAt_symm ⟨lo,hi⟩ nz (Real.hasStrictDerivAt_sin _)).hasDerivAt
    exact ((inv.comp x
      ((Real.hasDerivAt_sin x).const_mul k)).const_mul 2)
  have cv : Continuous v := by
    dsimp only [v]
    fun_prop (disch := intro x; exact (Real.sqrt_pos.mpr (rad x)).ne')
  have cg : Continuous g := by dsimp only [g]; fun_prop
  have changeVar := intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=Real.pi/2) (fun x _ => df x) cv.continuousOn cg
  have f0 : f 0 = 0 := by simp [f]
  have fend : f (Real.pi/2)=a := by
    simp only [f,k,Real.sin_pi_div_two,mul_one,
      Real.arcsin_sin (show -(Real.pi/2)≤a/2 by linarith [Real.pi_pos])
        (show a/2≤Real.pi/2 by linarith)]
    ring
  rw [f0,fend] at changeVar
  have ca : Real.cos a = 1-2*k^2 := by
    have eq := Real.cos_two_mul (a/2)
    rw [show 2*(a/2)=a by ring] at eq
    dsimp only [k]
    nlinarith only [eq,Real.sin_sq_add_cos_sq (a/2)]
  have point (x : ℝ) (hx : x∈uIcc (0:ℝ) (Real.pi/2)) :
      (g ∘ f) x*v x = (2*Real.sqrt 2*k^2)*
        (Real.cos x^2/Real.sqrt (1-k^2*Real.sin x^2)) := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    have hc : 0≤Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
    obtain ⟨lo,hi⟩ := sinbounds x
    have sr := Real.sin_arcsin lo.le hi.le
    have cr := Real.cos_two_mul (Real.arcsin (k*Real.sin x))
    have unit := Real.sin_sq_add_cos_sq (Real.arcsin (k*Real.sin x))
    rw [sr] at unit
    have square : Real.cos (f x)-Real.cos a=2*(k*Real.cos x)^2 := by
      dsimp only [f]
      rw [ca]
      nlinarith only [cr,unit,congrArg (fun z:ℝ=>k^2*z) (Real.sin_sq_add_cos_sq x)]
    change Real.sqrt (Real.cos (f x)-Real.cos a)*v x=_
    rw [square,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (mul_nonneg hk.le hc)]
    dsimp only [v]
    rw [mul_pow]
    ring
  calc
    _ = ∫ x in 0..Real.pi/2,(g ∘ f) x*v x := changeVar.symm
    _ = ∫ x in 0..Real.pi/2,(2*Real.sqrt 2*k^2)*(Real.cos x^2/Real.sqrt (1-k^2*Real.sin x^2)) :=
      intervalIntegral.integral_congr point
    _ = _ := intervalIntegral.integral_const_mul ..

end ClosedSimilarity.ZeroTurnCalibration
#print axioms ClosedSimilarity.ZeroTurnCalibration.half_angle_substitution
