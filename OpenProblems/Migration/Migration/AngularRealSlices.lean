import Migration.AngularRealLaw

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open AngularReality

private theorem mean_derivative {f : ℝ → ℝ} (per : Function.Periodic f PhysicalModes.period)
    (sm : ContDiff ℝ 4 f) (k : ℕ) (hk : k<4) : average (iteratedDeriv (k+1) f)=0 := by
  have perK (j : ℕ) : Function.Periodic (iteratedDeriv j f) PhysicalModes.period := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using per
    | succ j ih =>
      rw [iteratedDeriv_succ]
      intro s
      rw [←deriv_comp_add_const]
      exact congrArg (fun g : ℝ→ℝ => deriv g s) (funext ih)
  have d (s : ℝ) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f s) s := by
    rw [iteratedDeriv_succ]
    exact (sm.differentiable_iteratedDeriv k (by exact_mod_cast hk) s).hasDerivAt
  rw [average,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    ((sm.continuous_iteratedDeriv (k+1) (by exact_mod_cast (show k+1≤4 by omega))).intervalIntegrable ..)]
  have edge := perK k 0
  rw [zero_add] at edge
  rw [edge,sub_self,zero_div]

theorem spectral_third {h : ℝ} (x y : Spectrum h) (t : Icc (0:ℝ) h) (f : ℝ → ℝ)
    (sm : ContDiff ℝ 4 f) (per : Function.Periodic f PhysicalModes.period)
    (realPhase : reconstructedAngle x t = fun s => (f s:ℂ))
    (four : iteratedDeriv 4 (reconstructedAngle x t)=Field.field y t) :
    Field.field (Field.primitive y) t = fun s => ((iteratedDeriv 3 f s:ℝ):ℂ) := by
  rw [realPhase,cast_angular_jet sm (le_refl 4)] at four
  have avg (g : ℝ→ℝ) : Field.spaceMean (fun s => (g s:ℂ)) = (average g:ℂ) := by
    rw [Field.spaceMean,average,intervalIntegral.integral_ofReal,Complex.real_smul]
    push_cast
    ring
  symm
  apply Field.primitive_actual
  · intro s
    rw [←four,avg,mean_derivative per sm 3 (by decide),Complex.ofReal_zero,sub_zero]
    apply HasDerivAt.ofReal_comp
    rw [show iteratedDeriv 4 f=deriv (iteratedDeriv 3 f) from iteratedDeriv_succ]
    exact (sm.differentiable_iteratedDeriv 3 (by decide) s).hasDerivAt
  · rw [avg,mean_derivative per sm 2 (by decide),Complex.ofReal_zero]

def nativePhase {h : ℝ} (hh : 0<h) (x : Spectrum h) (t s : ℝ) :=
  (reconstructedAngle x (projIcc 0 h hh.le t) s).re

theorem nativePhase_regular {h : ℝ} (hh : 0<h) (x : Spectrum h)
    (realVal : ∀ t s, (reconstructedAngle x t s).im=0)
    (spatial : ∀ t, ContDiff ℝ 4 (reconstructedAngle x t)) (u : ℝ) :
    let t := projIcc 0 h hh.le u
    reconstructedAngle x t = (fun s => (nativePhase hh x u s:ℂ)) ∧
    ContDiff ℝ 4 (nativePhase hh x u) ∧ Function.Periodic (nativePhase hh x u) PhysicalModes.period := by
  let t := projIcc 0 h hh.le u
  have per := Field.field_periodic (Field.angleSpectrum x) t
  rw [show Field.field (Field.angleSpectrum x) t=reconstructedAngle x t from funext (Field.angle_field x t)] at per
  exact ⟨funext (fun s => Complex.ext rfl (realVal t s)),
    Complex.reCLM.contDiff.comp (spatial t),fun s => congrArg Complex.re (per s)⟩

theorem nativePhase_joint {h : ℝ} (hh : 0<h) (x y : Spectrum h)
    (realVal : ∀ t s, (reconstructedAngle x t s).im=0) (spatial : ∀ t, ContDiff ℝ 4 (reconstructedAngle x t))
    (four : ∀ t, iteratedDeriv 4 (reconstructedAngle x t)=Field.field y t) :
    let θ := nativePhase hh x
    Continuous (Function.uncurry θ) ∧
    Continuous (fun z : ℝ×ℝ => iteratedDeriv 1 (θ z.1) z.2) ∧
    Continuous (fun z : ℝ×ℝ => iteratedDeriv 2 (θ z.1) z.2) ∧
    Continuous (fun z : ℝ×ℝ => iteratedDeriv 3 (θ z.1) z.2) := by
  let P := projIcc 0 h hh.le
  let θ := nativePhase hh x
  have cp : Continuous P := continuous_projIcc
  have c (z : Spectrum h) : Continuous (fun u : ℝ×ℝ => (Field.field z (P u.1) u.2).re) :=
    Complex.continuous_re.comp ((Field.field_joint_continuous z).comp
      ((cp.comp continuous_fst).prodMk continuous_snd))
  refine ⟨(c (Field.angleSpectrum x)).congr (fun z => congrArg Complex.re (Field.angle_field x _ _)),
    (c (Field.tangentRate x)).congr ?_,(c (Field.secondRate x)).congr ?_,(c (Field.primitive y)).congr ?_⟩
  all_goals
    intro z
    obtain ⟨re,sm,per⟩ := nativePhase_regular hh x realVal spatial z.1
  · exact congrArg Complex.re (congrFun (spectral_first_two x (P z.1) (θ z.1) sm re).1 z.2)
  · exact congrArg Complex.re (congrFun (spectral_first_two x (P z.1) (θ z.1) sm re).2 z.2)
  · exact congrArg Complex.re (congrFun (spectral_third x y (P z.1) (θ z.1) sm per re (four _)) z.2)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.nativePhase_joint
