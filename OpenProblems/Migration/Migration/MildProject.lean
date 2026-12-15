import Migration.KernelFinal

/-! Unweighted mode equations for the phase in the native clock. -/

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes
set_option maxHeartbeats 900000

theorem jet_coeff {f : ℝ → ℂ} (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period)
    (m : ℕ) (n : ℤ) :
    coeff (iteratedDeriv m f) n = (Complex.I*(n:ℂ))^m * coeff f n := by
  have all (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j f) := by
    induction j with
    | zero => simpa using sm
    | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  induction m with
  | zero => rw [iteratedDeriv_zero,pow_zero,one_mul]
  | succ m ih =>
    have edge : iteratedDeriv m f period = iteratedDeriv m f 0 := by
      simpa only [zero_add] using periodic_iterated per m 0
    have df (x : ℝ) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f x) x := by
      rw [iteratedDeriv_succ]
      exact ((all m).differentiable (by decide) x).hasDerivAt
    rw [coeff_space n edge df (all (m+1)).continuous,ih,pow_succ',← mul_assoc]

variable {H : ℝ} {θ : ℝ → ℝ → ℝ}

theorem phase_mode (p : PhasePath H θ) {s : ℝ} (hs : s ∈ Ioo 0 H) (n : ℤ) :
    HasDerivAt (fun t => coeff (fun y => (θ t y : ℂ)) n)
      (coeff (fun y => (phaseNonlin (θ s) y : ℂ)) n -
        (n:ℂ)^4 * coeff (fun y => (θ s y : ℂ)) n) s := by
  let F := fun t y => (θ t y : ℂ)
  let D := fun t y => (phaseRate (θ t) y : ℂ)
  have d := coeff_time (F:=F) (D:=D) isOpen_Ioo
    (Complex.continuous_ofReal.comp p.cont).continuousOn
    (Complex.continuous_ofReal.comp p.rhs_cont).continuousOn
    (fun t ht y _ => (p.rate t ht y).ofReal_comp) n hs
  have sm : ContDiff ℝ 4 (F s) :=
    (Complex.ofRealCLM.contDiff.comp (p.smooth s)).of_le (by decide)
  have per : Function.Periodic (F s) period := fun y => congrArg Complex.ofReal (p.periodic s y)
  have four : iteratedDeriv 4 (F s) = fun x => ((iteratedDeriv 4 (θ s) x:ℝ):ℂ) :=
    cast_angular_jet ((p.smooth s).of_le (by decide)) le_rfl
  have split : D s = fun y => (phaseNonlin (θ s) y:ℂ) - iteratedDeriv 4 (F s) y := by
    funext y
    rw [four]
    simp only [D,phaseRate_split,Complex.ofReal_add,Complex.ofReal_neg]
    ring
  apply d.congr_deriv
  rw [split,coeff_sub (f:=fun y => (phaseNonlin (θ s) y:ℂ))
    (Complex.continuous_ofReal.comp (phaseNonlin_cont (p.smooth s)))
    (sm.continuous_iteratedDeriv 4 le_rfl),coeff_iterated_four per sm]

theorem phase_periodic (p : PhasePath H θ) (s : ℝ) :
    Function.Periodic (fun y => (phaseNonlin (θ s) y : ℂ)) period := by
  intro x
  have eq := scalarU_periodic (p.smooth s) (p.periodic s) x
  simp only [scalarU,tangentRate,periodic_jet (p.periodic s) 1 x,
    periodic_jet (p.periodic s) 2 x,sub_left_inj] at eq
  simp only [phaseNonlin,periodic_jet (p.periodic s) 1 x,
    periodic_jet (p.periodic s) 2 x,eq]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.jet_coeff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.phase_mode
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.phase_periodic
