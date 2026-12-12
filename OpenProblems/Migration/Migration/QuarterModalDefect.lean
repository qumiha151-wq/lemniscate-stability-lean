import Migration.QuarterFourSteps
import Migration.FourierQuarterHeat
import Migration.RestartDuhamelStrong

/-! Differential residuals for a trajectory in the weighted quarter coordinates. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Quarter
variable {h K : ℝ}

private theorem mode_sub (n t : ℝ) {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g) :
    mode n f t - mode n g t = mode n (fun s => f s - g s) t := by
  have ce : Continuous (fun s : ℝ => (Real.exp ((s-t)*n^4):ℂ)) := by fun_prop
  unfold mode
  rw [←intervalIntegral.integral_sub (f:=fun s => (Real.exp ((s-t)*n^4):ℂ)*f s)
    (g:=fun s => (Real.exp ((s-t)*n^4):ℂ)*g s) ((ce.mul cf).intervalIntegrable ..)
    ((ce.mul cg).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  exact fun _ _ => (mul_sub ..).symm

private theorem mode_scale (n t w : ℝ) (f : ℝ → ℂ) :
    mode n (fun s => w • f s) t = w • mode n f t := by
  unfold mode
  rw [←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  change _*(w • f s) = w • (_*f s)
  simp only [Complex.real_smul]
  ring

private theorem scaled_mode {n : ℤ} {t b : ℝ} (ht : 0≤t) (th : t≤h)
    (hk : 1≤K) (scale : 2*h*K^4=1) {f : ℝ → ℂ} (cf : Continuous f)
    (hf : ∀s∈Icc 0 t, ‖f s‖≤b) :
    ‖factor K n • ((1+(n:ℝ)^2) • mode n f t)‖ ≤ h*b := by
  rw [smul_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (factor_pos K n) (by positivity))]
  rw [factor, div_mul_cancel₀ _ (by positivity : 1+(n:ℝ)^2 ≠ 0)]
  exact QuarterHeat.mode_bound ht th (lt_of_lt_of_le zero_lt_one hk) scale cf hf

/-- Unlike the unweighted two-derivative estimate, this has gain exactly h
at the matched scale. No support restriction on the input is needed. -/
theorem scaled_lift_change (hh : 0<h) (hk : 1≤K) (scale : 2*h*K^4=1)
    (f g : Spectrum h) :
    ‖encode hk (lift hh f - lift hh g)‖ ≤ h * ‖f-g‖ := by
  have bound : ‖encode hk (lift hh f - lift hh g)‖ ≤ ‖h • (f-g)‖ := by
    apply lp.norm_mono (by norm_num : (1:ENNReal)≠0)
    intro n
    change ‖encode hk (lift hh f - lift hh g) n‖ ≤ ‖h • (f n-g n)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    let a := IccExtend hh.le (f n)
    let b := IccExtend hh.le (g n)
    have ca : Continuous a := continuous_IccExtend_iff.mpr (f n).continuous
    have cb : Continuous b := continuous_IccExtend_iff.mpr (g n).continuous
    change ‖factor K n • ((1+(n:ℝ)^2) • mode n a t -
      (1+(n:ℝ)^2) • mode n b t)‖ ≤ _
    rw [← smul_sub, mode_sub _ _ ca cb]
    apply scaled_mode t.property.1 t.property.2 hk scale (ca.sub cb)
    intro s hs
    exact (f n - g n).norm_coe_le_norm (projIcc 0 h hh.le s)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hh] using bound

/-- A continuous forcing for each mode of the comparison curve.
No spatial summability of the forcing itself is assumed. -/
def forcedModes (hh : 0<h) (a : Spectrum h) (F : ℤ → ℝ → ℂ) : Prop :=
  ∀ n : ℤ, ∀ s ∈ Ioo 0 h, HasDerivAt (IccExtend hh.le (a n))
    ((1+(n:ℝ)^2) • F n s - (n:ℝ)^4 • IccExtend hh.le (a n) s) s

theorem defect_of_forcedModes (hh : 0<h) (hk : 1≤K) (scale : 2*h*K^4=1)
    (a : Spectrum h) (F : ℤ → ℝ → ℂ) (cf : ∀ n, Continuous (F n))
    (force : forcedModes hh a F) (b : ℤ → ℝ) (sb : Summable b)
    (err : ∀ n, ∀s∈Icc 0 h, ‖IccExtend hh.le (angleRhs a n) s - F n s‖ ≤ b n) :
    ‖encode hk (picard hh (slice a (startTime hh)) a - a)‖ ≤ h * ∑' n, b n := by
  let u := encode hk (picard hh (slice a (startTime hh)) a - a)
  rw [←total, ←tsum_mul_left]
  apply (abs_summable u).tsum_le_tsum _ (sb.mul_left h)
  intro n
  have bn := (norm_nonneg _).trans (err n 0 ⟨le_rfl, hh.le⟩)
  apply (ContinuousMap.norm_le _ (mul_nonneg hh.le bn)).mpr
  intro t
  let w := 1+(n:ℝ)^2
  let z := IccExtend hh.le (a n)
  let f := IccExtend hh.le (angleRhs a n)
  have cz : Continuous z := continuous_IccExtend_iff.mpr (a n).continuous
  have ca : Continuous f := continuous_IccExtend_iff.mpr (angleRhs a n).continuous
  have wf : Continuous (fun s => w • F n s) := (cf n).const_smul w
  have e := mode_of_deriv (n:=(n:ℝ)) t.property.1 cz wf
    (f:=fun s => w • F n s) (fun s hs => force n s ⟨hs.1,hs.2.trans_le t.property.2⟩)
  have z0 : z 0 = a n (startTime hh) :=
    IccExtend_of_mem hh.le _ (show 0 ∈ Icc 0 h from ⟨le_rfl,hh.le⟩)
  have zt : z t = a n t := IccExtend_of_mem hh.le _ t.property
  rw [zt, z0, mode_scale] at e
  change ‖factor K n • ((Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ) * a n (startTime hh) +
    w • mode n f t - a n t)‖ ≤ _
  rw [e, add_sub_add_left_eq_sub, ←smul_sub, mode_sub _ _ ca (cf n)]
  exact scaled_mode t.property.1 t.property.2 hk scale (ca.sub (cf n))
    (fun s hs => err n s ⟨hs.1, hs.2.trans t.property.2⟩)

end MigrationGeometry.RestartDuhamel.Quarter
#print axioms MigrationGeometry.RestartDuhamel.Quarter.scaled_lift_change
#print axioms MigrationGeometry.RestartDuhamel.Quarter.defect_of_forcedModes
