import Migration.RestartDuhamel

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.QuarterHeat

def weight (K n : ℝ) := max 1 (n^2/K^2)

theorem step_exponential {x : ℝ} (hx : 0≤x) : 2*(1-Real.exp (-x))^2≤x := by
  let F : ℝ → ℝ := fun u=>u-2*(1-Real.exp (-u))^2
  let g : ℝ → ℝ := fun u=>(2*Real.exp (-u)-1)^2
  have d (u : ℝ) : HasDerivAt F (g u) u := by
    have d' := (hasDerivAt_id u).sub
      (((((hasDerivAt_id u).neg.exp).const_sub 1).pow 2).const_mul 2)
    apply d'.congr_deriv
    simp only [g,id_eq,Pi.neg_apply]
    ring
  have cg : Continuous g := by unfold g; fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x)
    (fun u _=>d u) (cg.intervalIntegrable ..)
  have z := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hx (fun u=>sq_nonneg (2*Real.exp (-u)-1))
  change 0≤∫ u in (0:ℝ)..x, g u at z
  rw [e] at z
  simpa [F,sub_nonneg] using z

theorem kernel {h t n K : ℝ} (ht : 0≤t) (th : t≤h) (hK : 0<K)
    (scale : 2*h*K^4=1) :
    weight K n*(∫ s in (0:ℝ)..t, Real.exp ((s-t)*n^4)) ≤ h := by
  let f := fun s : ℝ=>Real.exp ((s-t)*n^4)
  have cf : Continuous f := by unfold f; fun_prop
  let a := ∫ s in (0:ℝ)..t, f s
  have apos : 0≤a := intervalIntegral.integral_nonneg_of_forall ht (fun s=>(Real.exp_pos _).le)
  have bound : a≤t := by
    simpa [a] using intervalIntegral.integral_mono_on (μ:=volume) (f:=f) (g:=fun _=>1) ht
      (cf.intervalIntegrable ..) intervalIntegrable_const (fun s hs => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (by positivity)))
  change max 1 (n^2/K^2)*a≤h
  rw [max_mul_of_nonneg _ _ apos,one_mul]
  refine max_le (bound.trans th) ?_
  by_cases hn : n=0
  · simpa [hn] using ht.trans th
  have d (s : ℝ) : HasDerivAt f (f s*n^4) s := by
    apply (((((hasDerivAt_id s).sub_const t).mul_const (n^4)).exp)).congr_deriv
    dsimp [f]; ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (fun s _=>d s) ((cf.mul continuous_const).intervalIntegrable ..)
  rw [intervalIntegral.integral_mul_const] at ft
  change a*n^4=f t-f 0 at ft
  simp [f,neg_mul] at ft
  have e := step_exponential (x:=t*n^4) (mul_nonneg ht (by positivity))
  rw [←ft] at e
  have hh : 0≤h := ht.trans th
  have nn : 0<n^4 := by nlinarith only [sq_pos_of_ne_zero (pow_ne_zero 2 hn)]
  have e' : 2*(n^2*a)^2≤t := by
    apply (mul_le_mul_iff_left₀ nn).mp
    nlinarith only [e]
  have sq : (h*K^2)^2=h/2 := by nlinarith only [congrArg (fun v:ℝ=>h*v) scale]
  have goal : n^2*a≤h*K^2 := by
    apply (sq_le_sq₀ (mul_nonneg (sq_nonneg n) apos) (mul_nonneg hh (sq_nonneg K))).mp
    linarith only [e',th,sq]
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hK)]
  exact goal

theorem mode_bound {h t n K b : ℝ} (ht : 0≤t) (th : t≤h) (hK : 0<K)
    (scale : 2*h*K^4=1) {f : ℝ→ℂ} (cf : Continuous f) (hf : ∀s∈Icc 0 t, ‖f s‖≤b) :
    weight K n*‖mode n f t‖≤h*b := by
  let g := fun s : ℝ=>Real.exp ((s-t)*n^4)
  have cg : Continuous g := by unfold g; fun_prop
  have bnd := (intervalIntegral.norm_integral_le_integral_norm (f:=fun s => (g s:ℂ)*f s) ht).trans
    (intervalIntegral.integral_mono_on (μ:=volume) (g:=fun s=>g s*b) ht
      (((Complex.continuous_ofReal.comp cg).mul cf).norm.intervalIntegrable ..)
      ((cg.mul continuous_const).intervalIntegrable ..) (fun s hs => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hf s hs) (Real.exp_pos _).le))
  rw [intervalIntegral.integral_mul_const] at bnd
  have hb : 0≤b := (norm_nonneg _).trans (hf 0 (left_mem_Icc.mpr ht))
  have hw : 0≤weight K n := zero_le_one.trans (le_max_left ..)
  exact (mul_le_mul_of_nonneg_left bnd hw).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (kernel ht th hK scale) hb))

end MigrationGeometry.RestartDuhamel.QuarterHeat
#print axioms MigrationGeometry.RestartDuhamel.QuarterHeat.mode_bound
