import Migration.QuarterFixedReality
import Migration.AngularNativeLaunch

/-! Recover the radius and native angular equation on precisely the
interval of the fixed point. -/

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open AngularReality PhysicalModes GeometricRate
set_option maxHeartbeats 650000

theorem native_from_fixed {h : ℝ} (hh : 0<h) (f : ℝ → ℝ)
    (per : Function.Periodic f PhysicalModes.period) (sm : ContDiff ℝ ∞ f)
    {r₀ : ℝ} (pos : 0<r₀) (x : Spectrum h)
    (fixed : picard hh (phaseData (fun s => (f s:ℂ))
      (fun s => congrArg Complex.ofReal (per s))
      ((Complex.ofRealCLM.contDiff.comp sm).of_le (by decide))) x = x) :
    let θ := nativePhase hh x
    let r := radiusFromPhase r₀ θ
    θ 0=f ∧ r 0=r₀ ∧ Continuous r ∧ (∀ t,0<r t) ∧ SmoothNative 0 h r θ ∧
      Continuous (fun t => (r t:ℂ)*velocity (θ t) 0) := by
  obtain ⟨y,realVal,start,spatial,_,four,time⟩ := Field.real_on_interval hh f per sm x fixed
  let P := projIcc 0 h hh.le
  let θ := nativePhase hh x
  let r := radiusFromPhase r₀ θ
  let v := fun t s => (Field.field (angleRhs x-y) (P t) s).re
  obtain ⟨c,j₁,j₂,j₃⟩ := nativePhase_joint hh x y realVal spatial four
  obtain ⟨rc,dr,base⟩ := radial_quantities θ r₀ c j₁ j₂ j₃
  have cp : Continuous P := continuous_projIcc
  have eval (F : Spectrum h) : Continuous (fun z : ℝ×ℝ => (Field.field F (P z.1) z.2).re) :=
    Complex.continuous_re.comp ((Field.field_joint_continuous F).comp
      ((cp.comp continuous_fst).prodMk continuous_snd))
  have cv : Continuous (Function.uncurry v) := eval (angleRhs x-y)
  have dt (t : ℝ) (ht : t∈Ioo 0 h) (s : ℝ) : HasDerivAt (fun z => θ z s) (v t s) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (time t ht s)
  have dx (t s : ℝ) : HasDerivAt (θ t) (iteratedDeriv 1 (θ t) s) s := by
    rw [iteratedDeriv_one]
    exact ((nativePhase_regular hh x realVal spatial t).2.1.differentiable (by decide) s).hasDerivAt
  have joint := joint_one_of_partials isOpen_Ioo θ v (fun t => iteratedDeriv 1 (θ t))
    cv.continuousOn j₁.continuousOn dt (fun t _ s => dx t s)
  have dur : ContDiffOn ℝ 1 (fun z : ℝ×ℝ => r z.1) (Ioo 0 h ×ˢ (univ : Set ℝ)) :=
    (rc.comp contDiff_fst).contDiffOn
  have dz : ContDiffOn ℝ 1 (fun z : ℝ×ℝ => density r θ z.1 z.2) (Ioo 0 h ×ˢ (univ : Set ℝ)) := by
    have rz := Complex.ofRealCLM.contDiff.comp_contDiffOn dur
    have fz := Complex.ofRealCLM.contDiff.comp_contDiffOn joint
    exact rz.mul ((fz.mul (contDiffOn_const (c:=Complex.I))).cexp)
  have zc : Continuous (fun z : ℝ×ℝ => density r θ z.1 z.2) :=
    (Complex.continuous_ofReal.comp (rc.continuous.comp continuous_fst)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp c).mul (continuous_const (y:=Complex.I))))
  have eq : θ 0=f := by
    funext s
    change (reconstructedAngle x (projIcc 0 h hh.le 0) s).re=f s
    rw [projIcc_of_mem hh.le (show (0:ℝ)∈Icc 0 h from ⟨le_rfl,hh.le⟩),start]
    rfl
  refine ⟨eq,metric_launch r₀ θ,rc.continuous,metric_positive pos θ,
    ⟨zc.continuousOn,dz,fun t _ => (nativePhase_regular hh x realVal spatial t).2.1,
      fun t _ => (nativePhase_regular hh x realVal spatial t).2.2,fun t _ => dr t,?_⟩,base⟩
  intro t ht s
  obtain ⟨re,smθ,_⟩ := nativePhase_regular hh x realVal spatial t
  apply (dt t ht s).congr_deriv
  exact congrArg Complex.re (spectral_phase_rate x y (P t) (θ t) smθ re (four _) s)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.native_from_fixed
