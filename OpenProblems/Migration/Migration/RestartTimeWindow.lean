import Migration.RestartCommonSolution

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel

/-- Restrict a coefficient path to a window and reset its native clock to zero. -/
def windowTime {H l u:ℝ} (hl:0≤l) (hu:l+u≤H) : C(Icc (0:ℝ) u,Icc (0:ℝ) H) :=
  ⟨fun t=>⟨l+t.val,add_nonneg hl t.property.1,by linarith only [t.property.2,hu]⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

def windowSpectrum {H l u:ℝ} (hl:0≤l) (hu:l+u≤H) (x:Spectrum H) : Spectrum u := by
  refine ⟨fun n=>(x n).comp (windowTime hl hu),(lp.memℓp x).mono' ?_⟩
  intro n
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun t=>(x n).norm_coe_le_norm _)

private theorem window_add {H l u:ℝ} (hl:0≤l) (hu:l+u≤H) (x y:Spectrum H) :
    windowSpectrum hl hu (x+y)=windowSpectrum hl hu x+windowSpectrum hl hu y := by
  apply Subtype.ext;funext n;apply ContinuousMap.ext;intro t;rfl

private theorem window_smul {H l u:ℝ} (hl:0≤l) (hu:l+u≤H) (s:ℝ) (x:Spectrum H) :
    windowSpectrum hl hu (s • x)=s • windowSpectrum hl hu x := by
  apply Subtype.ext;funext n;apply ContinuousMap.ext;intro t;rfl

private theorem window_multiplier {H l u:ℝ} (hl:0≤l) (hu:l+u≤H) (w:ℤ→ℂ) (hw:∀n,‖w n‖≤1)
    (x:Spectrum H) : windowSpectrum hl hu (multiplier w hw x)=multiplier w hw (windowSpectrum hl hu x) := by
  apply Subtype.ext;funext n;apply ContinuousMap.ext;intro t;rfl

private theorem window_product {H l u:ℝ} (hl:0≤l) (hu:l+u≤H) (x y:Spectrum H) :
    windowSpectrum hl hu (product x y)=product (windowSpectrum hl hu x) (windowSpectrum hl hu y) := by
  apply Subtype.ext;funext n;apply ContinuousMap.ext;intro t
  change product x y n (windowTime hl hu t)=product (windowSpectrum hl hu x) (windowSpectrum hl hu y) n t
  rw [Field.product_at,Field.product_at]
  rfl

theorem window_rhs {H l u:ℝ} (hl:0≤l) (hu:l+u≤H) (x:Spectrum H) :
    windowSpectrum hl hu (angleRhs x)=angleRhs (windowSpectrum hl hu x) := by
  simp only [angleRhs,window_add,window_smul,window_product,window_multiplier]

theorem window_value {H l u:ℝ} (hl:0≤l) (hu:l+u≤H) (h0:0≤u) (hH:0≤H) (x:Spectrum H)
    (n:ℤ) {t:ℝ} (ht:t∈Icc 0 u) :
    IccExtend h0 (windowSpectrum hl hu x n) t=
      IccExtend hH (x n) (l+t) := by
  rw [IccExtend_of_mem _ _ ht,IccExtend_of_mem _ _ (show l+t∈Icc 0 H from (windowTime hl hu ⟨t,ht⟩).property)]
  rfl

/-- A fixed coefficient trajectory solves the modal differential equation
at every interior time, obtained by differentiating the convolution. -/
theorem strong_of_fixed {H:ℝ} (hH:0<H) (d:Data) {x:Spectrum H}
    (fixed:picard hH d x=x) (n:ℤ) {t:ℝ} (ht:t∈Ioo 0 H) :
    HasDerivAt (IccExtend hH.le (x n))
      ((1+(n:ℝ)^2:ℝ) • IccExtend hH.le (angleRhs x n) t-
       ((n:ℝ)^4:ℝ) • IccExtend hH.le (x n) t) t := by
  let m:ℝ:=n
  let w:=1+m^2
  let f:=IccExtend hH.le (angleRhs x n)
  let g:=fun r:ℝ=>(Real.exp (-r*m^4):ℂ)*d n+(w:ℝ) • mode m f r
  have val (r:ℝ) (hr:r∈Icc 0 H): IccExtend hH.le (x n) r=g r := by
    rw [IccExtend_of_mem _ _ hr]
    exact (congrArg (fun y:Spectrum H=>y n ⟨r,hr⟩) fixed).symm
  have expd:=(((hasDerivAt_id t).neg.mul_const (m^4)).exp).ofReal_comp
  have de:=expd.mul_const (d n)
  have cf:Continuous f:=continuous_IccExtend_iff.mpr (angleRhs x n).continuous
  have df:=mode_deriv m cf t
  have D:HasDerivAt g (w • f t-(m^4) • g t) t := by
    apply (de.add (df.const_smul w)).congr_deriv
    simp only [g,f,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,id_eq,Pi.neg_apply]
    push_cast
    ring
  rw [val t (Ioo_subset_Icc_self ht)]
  apply D.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact val r (Ioo_subset_Icc_self hr)

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.strong_of_fixed
