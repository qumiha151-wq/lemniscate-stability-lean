import Migration.LaurentNormalPrimitive
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

theorem mean_cap {f : ℝ → ℂ} {B : ℝ} (h : ∀ x ∈ Icc 0 period, ‖f x‖ ≤ B) :
    ‖coeff f 0‖ ≤ B := by
  rw [coeff_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr period_pos)]
  have t := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=period) (f:=f)
    (C:=B) (fun x hx => h x (by rw [uIoc_of_le period_pos.le] at hx; exact Ioc_subset_Icc_self hx))
  rw [sub_zero,abs_of_pos period_pos] at t
  exact (mul_le_mul_of_nonneg_left t (inv_nonneg.mpr period_pos.le)).trans_eq
    (by field_simp [period_pos.ne'])

/-- A primitive on the entire circle can be bounded by its oscillation.
Only pointwise bounds on the input are needed. -/
theorem MeanPrimitive.cap {f P : ℝ → ℂ} (pr : MeanPrimitive f P) (c : Continuous f)
    {B : ℝ} (b : 0≤B) (h : ∀ x ∈ Icc 0 period, ‖f x‖ ≤ B)
    {x : ℝ} (hx : x ∈ Icc 0 period) : ‖P x‖ ≤ 16*B := by
  have mean : coeff (fun y => P x-P y) 0=P x := by
    rw [coeff_sub continuous_const pr.cont,constant_coeff,if_pos rfl,pr.zero,sub_zero]
  rw [←mean]
  apply mean_cap
  intro y hy
  have a : Continuous (fun z => f z-coeff f 0) := c.sub continuous_const
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=y) (b:=x)
    (fun u _ => pr.slope u) (a.intervalIntegrable ..)]
  have t : |x-y|≤8 := by
    have r : period ≤ 8 := by unfold period; linarith [Real.pi_lt_four]
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hy.1,hx.2]⟩
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=2*B) ?_).trans
  · linarith only [mul_le_mul_of_nonneg_left t b]
  intro u hu
  have h1 : u ∈ Icc 0 period :=
    ⟨le_trans (le_min hy.1 hx.1) hu.1.le, le_trans hu.2 (max_le hy.2 hx.2)⟩
  exact (norm_sub_le ..).trans ((add_le_add (h u h1) (mean_cap h)).trans_eq (by ring))

def stressInput (v w : ℝ → ℝ) (x : ℝ) : ℂ := ((w x ^ 2 - v x ^ 4 / 2 : ℝ) : ℂ)

theorem stress_cap {v w : ℝ → ℝ} {V W : ℝ} (cv : Continuous v) (cw : Continuous w)
    (hv : ∀ x ∈ Icc 0 period, |v x|≤V) (hw : ∀ x ∈ Icc 0 period, |w x|≤W)
    {P : ℝ → ℂ} (pr : MeanPrimitive (stressInput v w) P)
    {x : ℝ} (hx : x ∈ Icc 0 period) :
    ‖P x‖ ≤ 16*(W^2+V^4/2) := by
  apply pr.cap (by unfold stressInput; fun_prop) (by positivity) _ hx
  intro u hu
  have a := pow_le_pow_left₀ (abs_nonneg _) (hv u hu) 4
  have b := pow_le_pow_left₀ (abs_nonneg _) (hw u hu) 2
  rw [sq_abs] at b
  rw [show |v u|^4=(|v u|^2)^2 by ring,sq_abs] at a
  rw [stressInput,Complex.norm_real,Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> nlinarith only [a,b,sq_nonneg (v u^2),sq_nonneg (w u),sq_nonneg W,sq_nonneg (V^2)]

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.stress_cap
