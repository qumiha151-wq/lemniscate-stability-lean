import Migration.ContinuationControl
import Migration.ContinuationClosure
import Migration.AngularLocalFlow

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes GeometricRate Flow OneSided
set_option maxHeartbeats 1200000

theorem runTime_congr {r h : ℝ} {θ χ : ℝ → ℝ → ℝ}
    (eq : ∀ t ∈ Icc 0 h, χ t = θ t) (hh : 0 ≤ h) : runTime r χ h = runTime r θ h := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hh] at ht
  have hs : (∫ s in (0:ℝ)..t, average (stress (χ s))) = ∫ s in (0:ℝ)..t, average (stress (θ s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [eq s ⟨hs.1,hs.2.trans ht.2⟩]
  simp only [radiusFromPhase, hs]

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem PhasePath.closed_start (p : PhasePath h θ)
    {γ : ℝ → ℂ} (perγ : Function.Periodic γ period)
    {r₀ : ℝ} (vel : ∀ s, HasDerivAt γ ((r₀:ℂ)*direction (θ 0 s)) s) :
    (∫ s in (0:ℝ)..period, density (radiusFromPhase r₀ θ) θ 0 s) = 0 := by
  have c : Continuous (fun s => (r₀:ℂ)*direction (θ 0 s)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (p.smooth 0).continuous).mul continuous_const))
  simp only [density, metric_launch]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => vel s) (c.intervalIntegrable ..)]
  have edge := perγ 0
  rw [zero_add] at edge
  rw [edge, sub_self]

/-- Physical evolution on precisely the interval measured by the native clock. -/
theorem PhasePath.physical (path : PhasePath h θ) (hh : 0 < h)
    {γ : ℝ → ℂ} (perγ : Function.Periodic γ period)
    {r₀ : ℝ} (pos : 0 < r₀) (vel : ∀ s, HasDerivAt γ ((r₀:ℂ)*direction (θ 0 s)) s) :
    ∃ X A, ElasticSlab γ (runTime r₀ θ h) X A := by
  let r := radiusFromPhase r₀ θ
  have S : SmoothNative 0 h r θ := path.native r₀
  have rc : Continuous r := path.r_cont r₀
  have pr : ∀ t, 0 < r t := metric_positive pos θ
  have base := (radial_quantities θ r₀ path.cont (path.joint 1) (path.joint 2) (path.joint 3)).2.2
  have init (s : ℝ) : density r θ 0 s = (r₀:ℂ)*direction (θ 0 s) := by
    rw [density, show r 0 = r₀ from metric_launch r₀ θ]
  have close := path.closed_start perγ vel
  let b := movingBase (γ 0) 0 r θ
  let Y := positionFromPhase b r θ
  have db (t : ℝ) : HasDerivAt b ((r t:ℂ)*velocity (θ t) 0) t :=
    (base.integral_hasStrictDerivAt (a:=0) (b:=t)).hasDerivAt.const_add (γ 0)
  have cb : Continuous b := continuous_iff_continuousAt.mpr (fun t => (db t).continuousAt)
  have cD : Continuous (fun z : Icc 0 h × ℝ => density r θ z.1.val z.2) :=
    S.densityContinuous.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property,mem_univ _⟩)
  have cInt := intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
    (f:=fun t : Icc 0 h => density r θ t.val) cD
  have cY : Continuous (fun z : Icc 0 h × ℝ => Y z.1.val z.2) :=
    (cb.comp (continuous_subtype_val.comp continuous_fst)).add cInt
  have y0 : Y 0 0=γ 0 := by simp [Y,b,positionFromPhase,movingBase]
  have spatial := fun t (ht : t∈Icc 0 h) => reconstruct_closed S b close ht (pr t)
  have move := fun t (ht : t∈Ioo 0 h) s => reconstructed_normal_law S b ht (pr t) (db t) s
  have initY : Y 0=γ := by
    have d (s : ℝ) : HasDerivAt (Y 0-γ) 0 s := by
      have e := ((spatial 0 ⟨le_rfl,hh.le⟩).2 s).1
      rw [init] at e
      simpa only [sub_self] using e.sub (vel s)
    funext s
    have cons := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv) s 0
    simpa only [Pi.sub_apply,y0,sub_self,sub_eq_zero] using cons
  let q := fun t => (r t)⁻¹
  have qc : Continuous q := rc.inv₀ (fun t => (pr t).ne')
  obtain ⟨p,clock,cc,cs,_,inv,rate⟩ := Clock.exists_inverse q qc (fun t => inv_pos.mpr (pr t)) hh
  let H := Clock.elapsed q 0 h
  have deadline : runTime r₀ θ h = H := by
    simp only [H, Clock.elapsed, q, inv_pow, inv_inv, r, runTime]
  rw [deadline]
  refine ⟨fun t => Y (clock t),fun t s => tangentRate (θ (clock t)) s/(r (clock t))^3,p,?_,?_,?_,?_⟩
  · exact (congrArg Y cs).trans initY
  · have cq : Continuous (fun z : Icc 0 H × ℝ => (⟨clock z.1.val,(inv _ z.1.property).1⟩ : Icc 0 h)) :=
      (cc.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
    exact cY.comp (cq.prodMk continuous_snd)
  · intro t ht
    have hc := (inv t ht).1
    obtain ⟨perY,dy⟩ := spatial _ hc
    refine ⟨perY,?_,fun s => (dy s).1.deriv.symm ▸ (dy s).2⟩
    change ContDiff ℝ ((4:WithTop ℕ∞)+1) (Y (clock t))
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun s => (dy s).1.differentiableAt,by simp,?_⟩
    rw [show deriv (Y (clock t))=density r θ (clock t) from funext (fun s => (dy s).1.deriv)]
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (S.slice _ hc)).mul contDiff_const))
  · intro t ht s
    obtain ⟨inc,val⟩ := inv _ (Ioo_subset_Icc_self ht)
    have interior : clock t∈Ioo 0 h := by
      refine ⟨lt_of_le_of_ne inc.1 ?_,lt_of_le_of_ne inc.2 ?_⟩
      · intro e
        rw [←e,Clock.elapsed,intervalIntegral.integral_same] at val
        exact ht.1.ne val
      · intro e
        rw [e] at val
        exact ht.2.ne val.symm
    apply ((move _ interior s).scomp t (rate t ht)).congr_deriv
    rw [smul_sub,smul_smul,smul_smul]
    unfold q
    change _ = (tangentRate (θ (clock t)) s/(r (clock t))^3) • tangent (positionFromPhase b r θ (clock t)) s -
      force (positionFromPhase b r θ (clock t)) s • normal (positionFromPhase b r θ (clock t)) s
    congr 1 <;> congr 1 <;> field_simp [(pr _).ne']

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.runTime_congr
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.closed_start
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.physical
