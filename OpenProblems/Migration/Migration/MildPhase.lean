import Migration.MildWindow
import Migration.MildSplit

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def liftAngle (f : ℝ → ℝ) : ℝ → ℂ := fun x => (f x:ℂ)

variable {a b H : ℝ} {θ : ℝ → ℝ → ℝ}

theorem lift_smooth {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (liftAngle f) := Complex.ofRealCLM.contDiff.comp sm

theorem lift_periodic {f : ℝ → ℝ} (per : Function.Periodic f period) :
    Function.Periodic (liftAngle f) period := fun x => congrArg Complex.ofReal (per x)

theorem lift_jet {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) {m : ℕ} (hm : m ≤ 4) (x : ℝ) :
    iteratedDeriv m (liftAngle f) x = ((iteratedDeriv m f x : ℝ) : ℂ) :=
  congrFun (cast_angular_jet (sm.of_le (by decide)) hm) x

theorem phase_path (p : PhasePath H θ) (ha : 0 ≤ a) (hb : b ≤ H) :
    ModePath a b (fun s => liftAngle (θ s)) (fun s => liftAngle (phaseNonlin (θ s))) where
  cont := (Complex.continuous_ofReal.comp p.cont).continuousOn
  source := (Complex.continuous_ofReal.comp p.nonlin_cont).continuousOn
  modal _s hs := phase_mode p ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩

/-- The forcing contribution to the third angular jet uses only the
undifferentiated nonlinearity, even on an interval beginning at launch. -/
theorem phase_third (p : PhasePath H θ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
    (small : b-a < (1/25:ℝ)^4) {N : ℝ} (hN : 0 ≤ N)
    (cost : ∀ s ∈ Ioo a b, ∀ y, |phaseNonlin (θ s) y| ≤ N) (x : ℝ) :
    |iteratedDeriv 3 (θ b) x| ≤
      ‖readout 3 (b-a) (liftAngle (θ a)) x‖ + 73/100*N*(4*root (b-a)) := by
  have ht := (phase_path p ha hb).window hab
    (lift_smooth (p.smooth a)) (lift_periodic (p.periodic a))
    (lift_smooth (p.smooth b)) (lift_periodic (p.periodic b))
    (m:=3) (by decide) kernel_three small (by norm_num) hN
    (fun s _ => Complex.continuous_ofReal.comp (phaseNonlin_cont (p.smooth s)))
    (fun s _ => phase_periodic p s)
    (fun s hs y => by simpa only [liftAngle,Complex.norm_real,Real.norm_eq_abs] using cost s hs y) x
  rw [allowance_three,lift_jet (p.smooth b) (by decide : 3 ≤ 4)] at ht
  have bound := (norm_sub_norm_le _ _).trans ht
  rw [Complex.norm_real,Real.norm_eq_abs] at bound
  linarith only [bound]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.lift_jet
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.phase_path
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.phase_third
