import Migration.ContinuationPhysical
import Migration.QuarterPhysicalClock

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes GeometricRate Flow OneSided
set_option maxHeartbeats 1200000

/-- Native time as a function of physical time. Only the values on the
specified physical interval are required to be inverse values. -/
structure NativeClock (r h : ℝ) (θ : ℝ → ℝ → ℝ) (clock : ℝ → ℝ) : Prop where
  cont : Continuous clock
  start : clock 0 = 0
  finish : clock (runTime r θ h) = h
  read : ∀ t ∈ Icc 0 (runTime r θ h), clock t ∈ Icc 0 h ∧ runTime r θ (clock t) = t
  rate : ∀ t ∈ Ioo 0 (runTime r θ h),
    HasDerivAt clock ((radiusFromPhase r θ (clock t))⁻¹ ^ 4) t

/-- Material position including the translation determined by the velocity at zero. -/
def mapX (γ : ℝ → ℂ) (r₀ : ℝ) (θ : ℝ → ℝ → ℝ) (clock : ℝ → ℝ) (t : ℝ) : ℝ → ℂ :=
  let r := radiusFromPhase r₀ θ
  positionFromPhase (movingBase (γ 0) 0 r θ) r θ (clock t)

def mapA (r₀ : ℝ) (θ : ℝ → ℝ → ℝ) (clock : ℝ → ℝ) (t x : ℝ) : ℝ :=
  tangentRate (θ (clock t)) x / (radiusFromPhase r₀ θ (clock t))^3

variable {r₀ h k : ℝ} {θ ψ : ℝ → ℝ → ℝ} {c d : ℝ → ℝ}

/-- Reconstruction using fixed formulas, including the inverse time map and the
derivative with respect to the spatial label on the entire closed interval. -/
theorem PhasePath.canonical (path : PhasePath h θ) (hh : 0 < h)
    {γ : ℝ → ℂ} (perγ : Function.Periodic γ period)
    (pos : 0 < r₀) (vel : ∀ s, HasDerivAt γ ((r₀:ℂ)*direction (θ 0 s)) s) :
    ∃ clock : ℝ → ℝ, NativeClock r₀ h θ clock ∧
      ElasticSlab γ (runTime r₀ θ h) (mapX γ r₀ θ clock) (mapA r₀ θ clock) ∧
      ∀ t ∈ Icc 0 (runTime r₀ θ h), ∀ x,
        HasDerivAt (mapX γ r₀ θ clock t) (density (radiusFromPhase r₀ θ) θ (clock t) x) x := by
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
  obtain ⟨p,clock,cc,cs,ce,inv,rate⟩ := Clock.exists_inverse q qc (fun t => inv_pos.mpr (pr t)) hh
  let H := Clock.elapsed q 0 h
  have elapsed (x : ℝ) : runTime r₀ θ x = Clock.elapsed q 0 x := by
    simp only [Clock.elapsed, q, inv_pow, inv_inv, r, runTime]
  have nc : NativeClock r₀ h θ clock := by
    refine ⟨cc, cs, ?_, ?_, ?_⟩
    · rwa [elapsed h]
    · intro t ht
      rw [elapsed h] at ht
      exact ⟨(inv t ht).1, (elapsed _).trans (inv t ht).2⟩
    · intro t ht
      rw [elapsed h] at ht
      exact rate t ht
  refine ⟨clock, nc, ?_, fun t ht x => ((spatial _ (nc.read t ht).1).2 x).1⟩
  rw [elapsed h]
  change ElasticSlab γ H (fun t => Y (clock t))
    (fun t s => tangentRate (θ (clock t)) s/(r (clock t))^3)
  refine ⟨p,?_,?_,?_,?_⟩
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

theorem PhasePath.clock_strict (path : PhasePath h θ) (pos : 0 < r₀) :
    StrictMono (runTime r₀ θ) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(path.clock_rate r₀ t).deriv]
  exact pow_pos (metric_positive pos θ t) _

theorem PhasePath.deadline_le (q : PhasePath k ψ) (r : ℝ)
    (eq : ∀ t ∈ Icc 0 h, ψ t = θ t) (hh : 0 ≤ h) (hk : h ≤ k) :
    runTime r θ h ≤ runTime r ψ k := by
  rw [← runTime_congr eq hh]
  exact q.clock_mono r hk

/-- Equality of phase histories fixes both the position and the tangential
speed, without a new choice of base point or spatial parametrization. -/
theorem PhasePath.overlap (q : PhasePath k ψ) (pos : 0 < r₀)
    (eq : ∀ t ∈ Icc 0 h, ψ t = θ t) (hc : NativeClock r₀ h θ c) (hd : NativeClock r₀ k ψ d)
    (γ : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc 0 (runTime r₀ θ h)) (hu : t ∈ Icc 0 (runTime r₀ ψ k)) :
    d t = c t ∧ mapX γ r₀ ψ d t = mapX γ r₀ θ c t ∧ mapA r₀ ψ d t = mapA r₀ θ c t := by
  obtain ⟨inc, inv⟩ := hc.read t ht
  have sub (s : ℝ) (hs : s ∈ Icc 0 (c t)) : s ∈ Icc 0 h :=
    ⟨hs.1, hs.2.trans inc.2⟩
  have same : d t = c t := by
    apply (q.clock_strict pos).injective
    rw [(hd.read t hu).2, runTime_congr (fun s hs => eq s (sub s hs)) inc.1, inv]
  have rad (s : ℝ) (hs : s ∈ Icc 0 h) :
      radiusFromPhase r₀ ψ s = radiusFromPhase r₀ θ s := by
    have int : (∫ u in (0:ℝ)..s, average (stress (ψ u))) =
        ∫ u in (0:ℝ)..s, average (stress (θ u)) := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [uIcc_of_le hs.1] at hu
      simp only [eq u ⟨hu.1,hu.2.trans hs.2⟩]
    simp only [radiusFromPhase, int]
  have base : movingBase (γ 0) 0 (radiusFromPhase r₀ ψ) ψ (c t) =
      movingBase (γ 0) 0 (radiusFromPhase r₀ θ) θ (c t) := by
    unfold movingBase
    apply congrArg ((γ 0) + ·)
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [uIcc_of_le inc.1] at hu
    simp only [eq u (sub u hu), rad u (sub u hu)]
  refine ⟨same, ?_, ?_⟩
  · funext x
    simp only [mapX, positionFromPhase, density, same, base, rad _ inc, eq _ inc]
  · funext x
    simp only [mapA, same, rad _ inc, eq _ inc]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.canonical
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.deadline_le
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.overlap
