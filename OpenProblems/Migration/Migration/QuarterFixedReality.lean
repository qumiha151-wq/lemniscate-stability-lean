import Migration.AngularShortTime
import Migration.RestartGlobalUnique

/-! Recover the strong real angle on a prescribed full interval from an
arbitrary fixed point. Reflection and global uniqueness preserve reality. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Field
open PhysicalModes AngularReality
set_option maxHeartbeats 650000

private theorem real_phase_coeff (f : ℝ → ℝ) (n : ℤ) :
    conj (coeff (fun s => (f s:ℂ)) (-n)) = coeff (fun s => (f s:ℂ)) n := by
  rw [PhysicalModes.coeff_integral,PhysicalModes.coeff_integral,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,
    ←intervalIntegral.intervalIntegral_conj]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [character,neg_neg,fourier_neg,map_mul,Complex.conj_ofReal]


theorem real_on_interval {h : ℝ} (hh : 0<h) (f : ℝ → ℝ)
    (per : Function.Periodic f period) (sm : ContDiff ℝ ∞ f) (x : Spectrum h)
    (fixed : picard hh (phaseData (fun s => (f s:ℂ))
      (fun s => congrArg Complex.ofReal (per s))
      ((Complex.ofRealCLM.contDiff.comp sm).of_le (by decide))) x = x) :
    ∃ y : Spectrum h,
      (∀ t s, (reconstructedAngle x t s).im = 0) ∧
      reconstructedAngle x ⟨0,le_rfl,hh.le⟩ = (fun s => (f s:ℂ)) ∧
      (∀ t, ContDiff ℝ 4 (reconstructedAngle x t)) ∧
      Continuous (fun z : Icc (0:ℝ) h × ℝ => iteratedDeriv 4 (reconstructedAngle x z.1) z.2) ∧
      (∀ t, iteratedDeriv 4 (reconstructedAngle x t) = field y t) ∧
      ∀ t ∈ Ioo 0 h, ∀ s, HasDerivAt (fun z => reconstructedAngle x (projIcc 0 h hh.le z) s)
        (field (angleRhs x-y) (projIcc 0 h hh.le t) s) t := by
  let g := fun s => (f s:ℂ)
  have pg : Function.Periodic g period := fun s => congrArg Complex.ofReal (per s)
  have cg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp sm
  let d := phaseData g pg (cg.of_le (by decide))
  have realD (n : ℤ) : conj (d (-n)) = d n := by
    simp only [d,phaseData_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,Int.cast_neg,neg_sq]
    rw [real_phase_coeff]

  have hd : reflectData d=d := Subtype.ext (funext realD)
  change picard hh d x=x at fixed
  have fr : picard hh d (reflect x)=reflect x := by
    rw [←hd,←reflect_picard,fixed]
  have eq : reflect x=x := global_fixed_unique hh d _ _ fr fixed
  have sym (n : ℤ) (t : Icc (0:ℝ) h) : conj (x (-n) t)=x n t :=
    congrArg (fun z : Spectrum h => z n t) eq
  have mom := phaseData_fourth g pg cg
  obtain ⟨y,fy⟩ := fixed_fourth_spectrum hh d x mom fixed
  obtain ⟨cs,c4⟩ := smooth_mild_slice hh d x mom fixed
  refine ⟨y,reconstructedAngle_im_zero x sym,?_,cs,c4,?_,fun t ht s => strong_time_rate hh d x y fixed fy ht s⟩
  · symm
    apply angle_of_weighted_coeff x _ g cg.continuous pg
    intro n
    have e := congrArg (fun z : Spectrum h => z n ⟨0,le_rfl,hh.le⟩) fixed.symm
    change _ = (Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*d n + (1+(n:ℝ)^2:ℝ) • mode n _ 0 at e
    apply Eq.trans _ (phaseData_apply g pg (cg.of_le (by decide)) n)
    simpa only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,mode,
      intervalIntegral.integral_same,smul_zero,add_zero] using e
  · intro t
    have j := spatial_four_jets x y fy t
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    rw [show deriv (reconstructedAngle x t) = _ from funext (fun s => (first_angle_deriv x t s).deriv),
      show deriv (field (tangentRate x) t) = _ from funext (fun s => (second_angle_deriv x t s).deriv),
      show deriv (field (secondRate x) t) = _ from funext (fun s => (j s).1.deriv)]
    exact funext (fun s => (j s).2.deriv)

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.real_on_interval
