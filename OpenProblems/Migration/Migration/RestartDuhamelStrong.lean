import Migration.RestartDuhamelExistence

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel

/-- Variation of constants on a closed forward time interval. Only the
interior differential equation and continuity up to the endpoints are needed. -/
theorem mode_of_deriv {t n : ℝ} (ht : 0≤t) {g f : ℝ→ℂ}
    (cg : Continuous g) (cf : Continuous f)
    (hg : ∀s∈Ioo 0 t, HasDerivAt g (f s-(n^4:ℝ) • g s) s) :
    g t=(Real.exp (-t*n^4):ℂ)*g 0+mode n f t := by
  let e := fun s:ℝ=>(Real.exp ((s-t)*n^4):ℂ)
  have ce : Continuous e := by dsimp [e];fun_prop
  have di : ∀s∈Ioo 0 t,HasDerivWithinAt (fun r=>e r*g r) (e s*f s) (Ioi s) s := by
    intro s hs
    have de:=((((hasDerivAt_id s).sub_const t).mul_const (n^4)).exp).ofReal_comp
    have dg:=de.mul (hg s hs)
    apply HasDerivAt.hasDerivWithinAt
    apply dg.congr_deriv
    simp only [e,id_eq,one_mul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have FTC:=intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (ce.mul cg).continuousOn di ((ce.mul cf).intervalIntegrable 0 t)
  change mode n f t=e t*g t-e 0*g 0 at FTC
  simp only [e,sub_self,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,zero_sub] at FTC
  rw [FTC];ring

/-- A continuous Fourier trajectory satisfying the actual modal angle ODE
on positive interior times agrees with the Picard expression also at the
launch edge. Here d carries the weight 1+n² of the initial angle. -/
theorem fixed_of_strong {h : ℝ} (hh : 0<h) (d : Data) (x : Spectrum h)
    (initial : ∀n, x n ⟨0,⟨le_rfl,hh.le⟩⟩=d n)
    (strong : ∀(n:ℤ) (s:ℝ), s∈Ioo 0 h →
      HasDerivAt (IccExtend hh.le (x n))
        ((1+(n:ℝ)^2:ℝ) • IccExtend hh.le (angleRhs x n) s -
          ((n:ℝ)^4:ℝ) • IccExtend hh.le (x n) s) s) :
    picard hh d x=x := by
  apply Subtype.ext;funext n
  apply ContinuousMap.ext;intro t
  let w:=1+(n:ℝ)^2
  let g:=IccExtend hh.le (x n)
  let f:=IccExtend hh.le (angleRhs x n)
  have cf : Continuous f := continuous_IccExtend_iff.mpr (angleRhs x n).continuous
  have cg : Continuous g := continuous_IccExtend_iff.mpr (x n).continuous
  have wf : Continuous (fun s:ℝ=>w • f s) := cf.const_smul w
  have e:=mode_of_deriv (n:=(n:ℝ)) t.property.1 cg wf
    (f:=fun s=>w • f s) (fun s hs=>strong n s ⟨hs.1,hs.2.trans_le t.property.2⟩)
  have split : mode n (fun s=>w • f s) t=w • mode n f t := by
    unfold mode
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr;intro s _
    change _*(w • f s)=w • (_*f s)
    simp only [Complex.real_smul];ring
  rw [split] at e
  have g0 : g 0=d n := (IccExtend_of_mem hh.le _ (show 0∈Icc 0 h from ⟨le_rfl,hh.le⟩)).trans (initial n)
  have gt : g (t:ℝ)=x n t := IccExtend_of_mem hh.le _ t.property
  rw [gt,g0] at e
  exact e.symm

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.fixed_of_strong
