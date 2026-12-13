import Migration.ContinuationRealData

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1000000

theorem continuous_weighted_coeff {u : ℝ → ℝ → ℝ}
    (c : Continuous (Function.uncurry u)) (n : ℤ) :
    Continuous (fun t => (1+(n:ℝ)^2) • coeff (fun x => (u t x:ℂ)) n) := by
  simp only [coeff_integral]
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun t s => character n s*(u t s:ℂ))
    (((character_cont n).comp continuous_snd).mul (Complex.continuous_ofReal.comp c))
    0 period
  exact (hi.const_smul (1/period:ℝ)).const_smul (1+(n:ℝ)^2:ℝ)

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

/-- The phase mode equation, with the weight used in the restart space. -/
theorem PhasePath.data_deriv (p : PhasePath h θ) (n : ℤ)
    {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun s => realData (θ s) (p.periodic s) (p.smooth s) n)
      ((1+(n:ℝ)^2) • coeff (fun x => (phaseNonlin (θ t) x:ℂ)) n -
        (n:ℝ)^4 • realData (θ t) (p.periodic t) (p.smooth t) n) t := by
  let F := fun t x => (θ t x:ℂ)
  let N := fun t x => (phaseNonlin (θ t) x:ℂ)
  have sm (s : ℝ) : ContDiff ℝ 4 (F s) :=
    (Complex.ofRealCLM.contDiff.comp (p.smooth s)).of_le (by decide)
  have four (s : ℝ) : iteratedDeriv 4 (F s) =
      fun x => ((iteratedDeriv 4 (θ s) x:ℝ):ℂ) :=
    cast_angular_jet ((p.smooth s).of_le (by decide)) le_rfl
  have c4 : Continuous (fun z : ℝ × ℝ => iteratedDeriv 4 (F z.1) z.2) := by
    simp_rw [four]
    exact Complex.continuous_ofReal.comp (p.joint 4)
  have eq (s : ℝ) (hs : s ∈ Ioo 0 h) (x : ℝ) (_ : x ∈ Icc 0 period) :
      HasDerivAt (fun r => F r x) (N s x - iteratedDeriv 4 (F s) x) s := by
    apply (p.rate s hs x).ofReal_comp.congr_deriv
    rw [phaseRate_split, four, Complex.ofReal_add, Complex.ofReal_neg]
    dsimp [N]
    ring
  exact project_pde (F:=F) (N:=N) isOpen_Ioo
    (Complex.continuous_ofReal.comp p.cont).continuousOn
    (Complex.continuous_ofReal.comp p.nonlin_cont).continuousOn c4.continuousOn
    (fun s _ x => congrArg Complex.ofReal (p.periodic s x))
    (fun s _ => sm s)
    (fun s _ => Complex.continuous_ofReal.comp (phaseNonlin_cont (p.smooth s)))
    eq n ht

theorem PhasePath.data_duhamel (p : PhasePath h θ) (n : ℤ) {t : ℝ} (ht : t ∈ Icc 0 h) :
    realData (θ t) (p.periodic t) (p.smooth t) n =
    (Real.exp (-t*(n:ℝ)^4):ℂ)*realData (θ 0) (p.periodic 0) (p.smooth 0) n +
    mode n (fun s => (1+(n:ℝ)^2) • coeff (fun x => (phaseNonlin (θ s) x:ℂ)) n) t :=
  mode_of_deriv (n:=(n:ℝ)) ht.1 (continuous_weighted_coeff p.cont n)
    (continuous_weighted_coeff (u:=fun s => phaseNonlin (θ s)) p.nonlin_cont n)
    (fun _ hs => p.data_deriv n ⟨hs.1,hs.2.trans_le ht.2⟩)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.data_duhamel
