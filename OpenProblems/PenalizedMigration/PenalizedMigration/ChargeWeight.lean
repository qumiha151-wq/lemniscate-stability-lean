import Migration.VariationLinear
import Migration.VariationInverse
import Migration.VariationReadout

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ}

def weight (a : ℝ) : Path h :=
  ⟨fun t => (Real.exp (a*(t:ℝ)) : ℂ), by fun_prop⟩

/-- A single multiplier on time commutes with all spatial operators. -/
def twist (a : ℝ) : Spectrum h →L[ℝ] Spectrum h := by
  let w : Path h := weight a
  let L : Spectrum h →ₗ[ℝ] Spectrum h := {
    toFun := fun x => ⟨fun n => w*x n, ((lp.memℓp x).norm.const_mul ‖w‖).mono
      (fun n => norm_mul_le w (x n))⟩
    map_add' := fun x y => Subtype.ext (funext (fun n => mul_add w (x n) (y n)))
    map_smul' := fun r x => Subtype.ext (funext (fun n => mul_smul_comm r w (x n))) }
  refine L.mkContinuous ‖w‖ (fun x => ?_)
  apply le_trans _ (show ‖‖w‖ • x‖ ≤ ‖w‖*‖x‖ from by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)])
  apply lp.norm_mono (by norm_num : (1:ENNReal)≠0)
  intro n
  change ‖w * x n‖ ≤ ‖‖w‖ • x n‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_mul_le .. 

theorem twist_at (a : ℝ) (x : Spectrum h) (n : ℤ) (t : Icc (0:ℝ) h) :
    twist a x n t = (Real.exp (a*(t:ℝ)):ℂ)*x n t := rfl

theorem twist_cancel (a : ℝ) (x : Spectrum h) : twist (-a) (twist a x) = x := by
  apply Subtype.ext
  funext n
  apply ContinuousMap.ext; intro t
  change twist (-a) (twist a x) n t = x n t
  rw [twist_at,twist_at,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add,neg_mul,neg_add_cancel,
    Real.exp_zero,Complex.ofReal_one,one_mul]

private theorem kernel {t n c : ℝ} (ht : 0 ≤ t) (hc : 1 ≤ c) :
    (1+n^2)*(∫ s in (0:ℝ)..t, Real.exp ((s-t)*(n^4+c^2))) ≤ 2/c := by
  let K := fun s : ℝ => Real.exp ((s-t)*(n^4+c^2))
  have ck : Continuous K := by dsimp [K]; fun_prop
  have d (s : ℝ) : HasDerivAt K (K s*(n^4+c^2)) s := by
    apply ((((hasDerivAt_id s).sub_const t).mul_const (n^4+c^2)).exp).congr_deriv
    dsimp [K]; ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun s _ => d s)
    ((ck.mul continuous_const).intervalIntegrable ..)
  rw [intervalIntegral.integral_mul_const] at ft
  have hb : (∫ s in (0:ℝ)..t,K s)*(n^4+c^2) ≤ 1 := by
    rw [ft]
    simpa [K] using (show 1-Real.exp ((0-t)*(n^4+c^2)) ≤ 1 by linarith [Real.exp_pos ((0-t)*(n^4+c^2))])
  have hi : 0 ≤ (∫ s in (0:ℝ)..t, K s) :=
    intervalIntegral.integral_nonneg ht (fun s _ => (Real.exp_pos _).le)
  have hr : (1+n^2)*c ≤ 2*(n^4+c^2) := by
    nlinarith only [sq_nonneg (n^2-c),sq_nonneg (n^2),mul_nonneg (by linarith : 0≤c) (sub_nonneg.mpr hc)]
  apply (le_div_iff₀ (zero_lt_one.trans_le hc)).mpr
  change (1+n^2)*(∫ s in (0:ℝ)..t, K s)*c ≤ _
  linarith only [mul_le_mul_of_nonneg_right hr hi,hb]

private theorem weighted_mode (hh : 0<h) {c : ℝ} (hc : 1 ≤ c) (n : ℝ) (f : Path h)
    (t : Icc (0:ℝ) h) :
    ‖(Real.exp (-(c^2)*(t:ℝ)):ℂ) *
      ((1+n^2:ℝ) • mode n (IccExtend hh.le (weight (h:=h) (c^2)*f : Path h)) t)‖ ≤ (2/c)*‖f‖ := by
  let K := fun s : ℝ => Real.exp ((s-(t:ℝ))*(n^4+c^2))
  let g := IccExtend hh.le f
  have ck : Continuous K := by dsimp [K]; fun_prop
  have cg : Continuous g := continuous_IccExtend_iff.mpr f.continuous
  have eq : (Real.exp (-(c^2)*(t:ℝ)):ℂ) * mode n (IccExtend hh.le (weight (h:=h) (c^2)*f : Path h)) t =
      ∫ s in (0:ℝ)..(t:ℝ), (K s:ℂ)*g s := by
    rw [mode,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have mem : s ∈ Icc 0 h := ⟨hs.1,hs.2.trans t.property.2⟩
    dsimp only [g,K]
    rw [IccExtend_of_mem _ _ mem,IccExtend_of_mem _ _ mem]
    change _ * (_ * ((Real.exp (c^2*s):ℂ)*f ⟨s,mem⟩)) = _
    rw [←mul_assoc,←mul_assoc,←Complex.ofReal_mul,←Complex.ofReal_mul,
      ←Real.exp_add,←Real.exp_add,show -(c^2)*(t:ℝ)+(s-(t:ℝ))*n^4+c^2*s=(s-(t:ℝ))*(n^4+c^2) by ring]
  have bnd := (intervalIntegral.norm_integral_le_integral_norm (f:=fun s => (K s:ℂ)*g s) t.property.1).trans
    (intervalIntegral.integral_mono_on (μ:=volume) (g:=fun s=>K s*‖f‖) t.property.1
      (((Complex.continuous_ofReal.comp ck).mul cg).norm.intervalIntegrable ..)
      ((ck.mul continuous_const).intervalIntegrable ..) (fun s hs => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        dsimp only [g]
        rw [IccExtend_of_mem _ _ (show s∈Icc 0 h from ⟨hs.1,hs.2.trans t.property.2⟩)]
        exact f.norm_coe_le_norm _))
  rw [intervalIntegral.integral_mul_const] at bnd
  rw [mul_smul_comm,eq,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left bnd (by positivity : 0≤1+n^2)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (kernel t.property.1 hc) (norm_nonneg _)

/-- Exponential time weights remove the smallness condition on the time horizon. -/
theorem damped_gain (hh : 0<h) {c : ℝ} (hc : 1≤c) (x : Spectrum h) :
    ‖twist (-(c^2)) (lift hh (twist (c^2) x))‖ ≤ (2/c)*‖x‖ := by
  have hp : 0 < c := zero_lt_one.trans_le hc
  have b : ‖twist (-(c^2)) (lift hh (twist (c^2) x))‖ ≤ ‖(2/c) • x‖ := by
    apply lp.norm_mono (by norm_num : (1:ENNReal)≠0)
    intro n
    change ‖twist (-(c^2)) (lift hh (twist (c^2) x)) n‖ ≤ ‖(2/c) • x n‖
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (ContinuousMap.norm_le _ (by positivity)).2 (weighted_mode hh hc n (x n))
  rwa [norm_smul,Real.norm_of_nonneg (by positivity)] at b

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.twist_cancel
#print axioms MigrationGeometry.RestartDuhamel.Charge.damped_gain
