import Migration.AngularModeEnvelope

/-! A fixed time-slab norm controlling four material derivatives of the
integrated biharmonic semigroup, including its constant Fourier mode. -/

noncomputable section
open MeasureTheory Set
namespace MigrationGeometry.CartesianSlab

theorem kernel_weight {h t n : ℝ} (ht : 0 ≤ t) (th : t ≤ h) :
    max 1 (h*n^4) * (∫ s in (0:ℝ)..t, Real.exp ((s-t)*n^4)) ≤ h := by
  let K := fun s : ℝ => Real.exp ((s-t)*n^4)
  have ck : Continuous K := by dsimp [K]; fun_prop
  have bound : (∫ s in (0:ℝ)..t, K s) ≤ t := by
    simpa using intervalIntegral.integral_mono_on (μ:=volume) (f:=K) (g:=fun _ => 1) ht
      (ck.intervalIntegrable ..) intervalIntegrable_const (fun x hx => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (by positivity)))
  have d (s : ℝ) : HasDerivAt K (K s*n^4) s := by
    apply (((((hasDerivAt_id s).sub_const t).mul_const (n^4)).exp)).congr_deriv
    dsimp [K]; ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun s _ => d s)
    ((ck.mul continuous_const).intervalIntegrable ..)
  rw [intervalIntegral.integral_mul_const] at ft
  have hb : (∫ s in (0:ℝ)..t,K s)*n^4 ≤ 1 := by
    rw [ft]
    simpa [K] using (show 1-Real.exp ((0-t)*n^4) ≤ 1 by linarith [Real.exp_pos ((0-t)*n^4)])
  change max 1 (h*n^4) * (∫ s in (0:ℝ)..t,K s) ≤ h
  rcases le_total 1 (h*n^4) with le | le
  · rw [max_eq_right le]
    linarith only [mul_le_mul_of_nonneg_left hb (ht.trans th)]
  · rw [max_eq_left le,one_mul]
    exact bound.trans th

theorem duhamel_mode {h t n b : ℝ} (ht : 0 ≤ t) (th : t ≤ h)
    {f : ℝ → ℂ} (cf : Continuous f) (hf : ∀ x ∈ Icc 0 t, ‖f x‖ ≤ b) :
    max 1 (h*n^4) * ‖∫ s in (0:ℝ)..t, (Real.exp ((s-t)*n^4):ℂ)*f s‖ ≤ h*b := by
  let K := fun s : ℝ => Real.exp ((s-t)*n^4)
  have ck : Continuous K := by dsimp [K]; fun_prop
  have bnd := (intervalIntegral.norm_integral_le_integral_norm (f:=fun s => (K s:ℂ)*f s) ht).trans
    (intervalIntegral.integral_mono_on (μ:=volume) (g:=fun s=>K s*b) ht
      (((Complex.continuous_ofReal.comp ck).mul cf).norm.intervalIntegrable ..)
      ((ck.mul continuous_const).intervalIntegrable ..) (fun x hx => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hf x hx) (Real.exp_pos _).le))
  rw [intervalIntegral.integral_mul_const] at bnd
  calc
    _ ≤ max 1 (h*n^4)*((∫ s in (0:ℝ)..t,K s)*b) :=
      mul_le_mul_of_nonneg_left bnd (le_trans zero_le_one (le_max_left ..))
    _ = (max 1 (h*n^4)*(∫ s in (0:ℝ)..t,K s))*b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (kernel_weight ht th)
      ((norm_nonneg _).trans (hf 0 (left_mem_Icc.mpr ht)))

#print axioms duhamel_mode
end MigrationGeometry.CartesianSlab
