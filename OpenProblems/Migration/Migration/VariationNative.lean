import Migration.VariationSolution
import Migration.VariationTrace
import Migration.ContinuationUnique

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes AngularReality Weighted
open scoped ComplexConjugate
namespace AngleRecovery

private theorem solve_re_jet (f : ℝ → ℂ) (s : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun u => (f u).re)=(fun u => (iteratedDeriv j f u).re) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext u
    have smoothJet (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k f) := by
      induction k with
      | zero => simpa using s
      | succ k step => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp step).2
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      (((smoothJet j).differentiable (by simp) u).hasDerivAt)).deriv


/-- The smooth map on data produces an actual real phase path on smooth
periodic real input. No reality assumption on a separately chosen solution. -/
theorem actual_step {D : ℝ} (S : LaunchStep D) {f : ℝ → ℝ}
    (per : Function.Periodic f period) (sm : ContDiff ℝ ∞ f)
    (bound : ‖realData f per sm‖ < D+1) :
    let x := S.solve (realData f per sm)
    PhasePath S.h (nativePhase S.pos x) ∧ nativePhase S.pos x 0 = f ∧
    ∀ t y, (reconstructedAngle x t y).im = 0 := by
  let h := S.h
  have hh : 0<h := S.pos
  let g := fun s => (f s:ℂ)
  have pg : Function.Periodic g period := fun s => congrArg Complex.ofReal (per s)
  have sg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp sm
  let d := phaseData g pg (sg.of_le (by decide))
  have rd (n : ℤ) : conj (d (-n))=d n := by
    simp only [d,phaseData_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,Int.cast_neg,neg_sq]
    rw [coeff_integral,coeff_integral,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,
      ←intervalIntegral.intervalIntegral_conj]
    congr 2
    apply intervalIntegral.integral_congr
    intro s _
    simp only [g,character,neg_neg,fourier_neg,map_mul,Complex.conj_ofReal]
  let x := S.solve d
  have fixed : picard hh d x=x := (S.solve_spec bound).2
  have sym (n : ℤ) (t : Icc (0:ℝ) h) : conj (x (-n) t)=x n t := by
    have he : reflectData d = d := Subtype.ext (funext rd)
    have rx : reflect x = x := by
      apply S.solve_unique (d:=d) bound ((reflect_norm x).le.trans (S.solve_spec bound).1)
      calc
        picard hh d (reflect x) = picard hh (reflectData d) (reflect x) := by rw [he]
        _ = reflect x := by rw [←reflect_picard,fixed]
    exact congrArg (fun z : Spectrum h => z n t) rx
  let θ := nativePhase hh x
  let P := projIcc 0 h hh.le
  have cp : Continuous P := continuous_projIcc
  have mx := all_moments hh d x (smooth_data_moments g pg sg) fixed
  have ma (j : ℕ) : HasMoment j (Field.angleSpectrum x) := (mx j).multiplier _ _
  obtain ⟨smooth,jets⟩ := field_jets ma
  have rep (t : Icc (0:ℝ) h) : Field.field (Field.angleSpectrum x) t=reconstructedAngle x t :=
    funext (Field.angle_field x t)
  simp only [rep] at smooth jets
  have cs := fun t => (smooth t).of_le (show (4:WithTop ℕ∞)≤∞ by decide)
  have realV := reconstructedAngle_im_zero x sym
  have initial : reconstructedAngle x ⟨0,le_rfl,hh.le⟩=g := by
    symm
    apply Field.angle_of_weighted_coeff x _ g sg.continuous pg
    intro n
    have e := congrArg (fun z : Spectrum h => z n ⟨0,le_rfl,hh.le⟩) fixed.symm
    change _=(Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*d n+(1+(n:ℝ)^2:ℝ) • mode n _ 0 at e
    apply Eq.trans _ (phaseData_apply g pg (sg.of_le (by decide)) n)
    simpa only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,mode,
      intervalIntegral.integral_same,smul_zero,add_zero] using e
  refine ⟨⟨fun t => Complex.reCLM.contDiff.comp (smooth (P t)),
    fun t => (nativePhase_regular hh x realV cs t).2.2, ?_, ?_⟩, ?_,realV⟩
  · intro j
    have c := Complex.continuous_re.comp ((jets j).comp ((cp.comp continuous_fst).prodMk continuous_snd))
    apply c.congr
    intro z
    exact (congrFun (solve_re_jet _ (smooth (P z.1)) j) z.2).symm
  · obtain ⟨y,fy⟩ := fixed_fourth_spectrum hh d x (phaseData_fourth g pg sg) fixed
    intro t ht s
    have time := Field.strong_time_rate hh d x y fixed fy ht s
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t time).congr_deriv
    obtain ⟨R,smθ,_⟩ := nativePhase_regular hh x realV cs t
    have jj := Field.spatial_four_jets x y fy (P t)
    have four : iteratedDeriv 4 (reconstructedAngle x (P t))=Field.field y (P t) := by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero]
      rw [show deriv (reconstructedAngle x (P t))=_ from funext (fun s => (Field.first_angle_deriv x _ s).deriv),
        show deriv (Field.field (Field.tangentRate x) (P t))=_ from funext (fun s => (Field.second_angle_deriv x _ s).deriv),
        show deriv (Field.field (Field.secondRate x) (P t))=_ from funext (fun s => (jj s).1.deriv)]
      exact funext (fun s => (jj s).2.deriv)
    exact congrArg Complex.re (spectral_phase_rate x y (P t) (θ t) smθ R four s)
  · funext s
    change (reconstructedAngle x (projIcc 0 h hh.le 0) s).re=f s
    rw [projIcc_of_mem hh.le (show (0:ℝ)∈Icc 0 h from ⟨le_rfl,hh.le⟩),initial]
    rfl

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.actual_step
