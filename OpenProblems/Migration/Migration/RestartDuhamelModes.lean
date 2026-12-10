import Migration.RestartDuhamelStrong
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.PhysicalModes

abbrev period : ℝ := 2*Real.pi
theorem period_pos : 0<period := by dsimp [period]; positivity

/-- The normalized coefficient on the geometric circle of length 2π, using e^(inx). -/
def coeff (f : ℝ→ℂ) (n : ℤ) : ℂ := fourierCoeffOn period_pos f n
def character (n : ℤ) (s : ℝ) : ℂ := fourier (-n) (s:AddCircle (period-0))
theorem character_cont (n : ℤ) : Continuous (character n) :=
  (fourier (-n)).continuous.comp (AddCircle.continuous_mk' (period-0))

theorem coeff_integral (f : ℝ→ℂ) (n : ℤ) :
    coeff f n=(1/period:ℝ) • ∫s in (0:ℝ)..period, character n s*f s := by
  rw [coeff,fourierCoeffOn_eq_integral]
  exact congrArg (fun z:ℝ=>z • ∫s in (0:ℝ)..period,character n s*f s)
    (show (1/(period-0):ℝ)=1/period by rw [sub_zero])

theorem coeff_sub {f g : ℝ→ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    coeff (fun s=>f s-g s) n=coeff f n-coeff g n := by
  simp only [coeff_integral,mul_sub]
  rw [intervalIntegral.integral_sub (f:=fun s=>character n s*f s) (g:=fun s=>character n s*g s)
    (((character_cont n).mul hf).intervalIntegrable ..)
    (((character_cont n).mul hg).intervalIntegrable ..),smul_sub]

/-- One integration by parts. The zero frequency uses closure of the primitive. -/
theorem coeff_space {f g : ℝ→ℂ} (n : ℤ) (edge : f period=f 0)
    (df : ∀s,HasDerivAt f (g s) s) (cg : Continuous g) :
    coeff g n=Complex.I*(n:ℂ)*coeff f n := by
  by_cases hn : n=0
  · subst n
    have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=period)
      (fun s _=>df s) (cg.intervalIntegrable ..)
    simp [coeff,fourierCoeffOn_eq_integral,hi,edge]
  · have e:=fourierCoeffOn_of_hasDerivAt period_pos hn (fun s _=>df s) (cg.intervalIntegrable ..)
    rw [edge,sub_self,mul_zero,zero_sub] at e
    change fourierCoeffOn period_pos g n=Complex.I*(n:ℂ)*fourierCoeffOn period_pos f n
    rw [e]
    have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn' : (n:ℂ)≠0 := by exact_mod_cast hn
    simp only [period,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_zero,sub_zero]
    field_simp [hp,hn',Complex.I_ne_zero]

theorem coeff_fourth {f v w j k : ℝ→ℂ} (n : ℤ)
    (ef:f period=f 0) (ev:v period=v 0) (ew:w period=w 0) (ej:j period=j 0)
    (df:∀s,HasDerivAt f (v s) s) (dv:∀s,HasDerivAt v (w s) s)
    (dw:∀s,HasDerivAt w (j s) s) (dj:∀s,HasDerivAt j (k s) s) (ck:Continuous k) :
    coeff k n=(n:ℂ)^4*coeff f n := by
  have c {v w : ℝ→ℂ} (d:∀s,HasDerivAt v (w s) s) : Continuous v :=
    continuous_iff_continuousAt.mpr (fun s=>(d s).continuousAt)
  rw [coeff_space n ej dj ck,coeff_space n ew dw (c dj),coeff_space n ev dv (c dw),
    coeff_space n ef df (c dv)]
  linear_combination (norm := ring_nf) ((n:ℂ)^4*coeff f n*(Complex.I^2-1)) * Complex.I_sq

private theorem slice {F : ℝ→ℝ→ℂ} {I : Set ℝ} {t:ℝ}
    (hf : ContinuousOn (fun z:ℝ×ℝ=>F z.1 z.2) (I ×ˢ Icc 0 period)) (ht:t∈I) :
    ContinuousOn (F t) (Icc 0 period) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs=>⟨ht,hs⟩)

/-- Differentiate the true spatial integral on an open set of ages. Joint continuity
on the slab supplies the locally uniform bound on the time derivative. -/
theorem integral_time {F D : ℝ→ℝ→ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContinuousOn (fun z:ℝ×ℝ=>F z.1 z.2) (I ×ˢ Icc 0 period))
    (hd : ContinuousOn (fun z:ℝ×ℝ=>D z.1 z.2) (I ×ˢ Icc 0 period))
    (der : ∀t∈I,∀s∈Icc 0 period,HasDerivAt (fun r=>F r s) (D t s) t)
    {t:ℝ} (ht:t∈I) :
    HasDerivAt (fun r=>∫s in (0:ℝ)..period,F r s) (∫s in (0:ℝ)..period,D t s) t := by
  obtain ⟨r,hr,hrI⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds ht)
  have dc:=hd.mono (show Metric.closedBall t r ×ˢ Icc 0 period⊆I ×ˢ Icc 0 period from
    fun _ h=>⟨hrI h.1,h.2⟩)
  obtain ⟨M,hM⟩:=((isCompact_closedBall t r).prod isCompact_Icc).bddAbove_image dc.norm
  simp only [intervalIntegral.integral_of_le period_pos.le]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioc 0 period))
    (F':=D) (bound:=fun _=>M) (Metric.closedBall_mem_nhds t hr) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hI.mem_nhds ht] with x hx
    exact ((slice hf hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ((slice hf ht).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · exact ((slice hd ht).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx
    exact hM (mem_image_of_mem _ (show (x,s)∈Metric.closedBall t r ×ˢ Icc 0 period from
      ⟨hx,Ioc_subset_Icc_self hs⟩))
  · exact (intervalIntegrable_const : IntervalIntegrable (fun _:ℝ=>M) volume 0 period).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx
    exact der x (hrI hx) s (Ioc_subset_Icc_self hs)

theorem coeff_time {F D : ℝ→ℝ→ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContinuousOn (fun z:ℝ×ℝ=>F z.1 z.2) (I ×ˢ Icc 0 period))
    (hd : ContinuousOn (fun z:ℝ×ℝ=>D z.1 z.2) (I ×ˢ Icc 0 period))
    (der : ∀t∈I,∀s∈Icc 0 period,HasDerivAt (fun r=>F r s) (D t s) t)
    (n:ℤ) {t:ℝ} (ht:t∈I) :
    HasDerivAt (fun r=>coeff (F r) n) (coeff (D t) n) t := by
  simp only [coeff_integral]
  have c : ContinuousOn (fun z:ℝ×ℝ=>character n z.2) (I ×ˢ Icc 0 period) :=
    ((character_cont n).comp continuous_snd).continuousOn
  exact (integral_time (F:=fun r s=>character n s*F r s) (D:=fun r s=>character n s*D r s)
    hI (c.mul hf) (c.mul hd) (fun r hr s hs=>(der r hr s hs).const_mul _) ht).const_smul (1/period:ℝ)

end MigrationGeometry.RestartDuhamel.PhysicalModes
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.coeff_time
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.coeff_fourth
