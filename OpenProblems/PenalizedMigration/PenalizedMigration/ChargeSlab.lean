import PenalizedMigration.ChargeStart
import Migration.VariationRestart

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem continuous_fourth (p : PhasePath h θ) :
    Continuous (fun z : ℝ × ℝ => iteratedDeriv 4 (fun x => (θ z.1 x:ℂ)) z.2) := by
  let F := fun t x => (θ t x:ℂ)
  have four (s : ℝ) : iteratedDeriv 4 (F s) =
      fun x => ((iteratedDeriv 4 (θ s) x:ℝ):ℂ) :=
    cast_angular_jet ((p.smooth s).of_le (by decide)) le_rfl
  have c4 : Continuous (fun z : ℝ × ℝ => iteratedDeriv 4 (F z.1) z.2) := by
    simp_rw [four]
    exact Complex.continuous_ofReal.comp (p.joint 4)
  exact c4

theorem pull_continuous (h : ℝ) (G : ℝ → ℝ → ℂ)
    (cp : Continuous (fun z : ℝ × ℝ => G z.1 z.2)) :
    Continuous (fun z : Icc (0:ℝ) h × ℝ => G z.1.val z.2) :=
  cp.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

def restrictSlab (F : ℝ → ℝ → ℂ)
    (c : Continuous (Function.uncurry F)) (pf : ∀ t, Function.Periodic (F t) period)
    (sf : ∀ t, ContDiff ℝ 4 (F t))
    (j : Continuous (fun z : ℝ × ℝ => iteratedDeriv 4 (F z.1) z.2)) : SmoothSlab h := by
  let e : Icc (0:ℝ) h × ℝ → ℝ × ℝ := fun z => (z.1.val,z.2)
  have ce : Continuous e := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact ⟨fun t => F t, c.comp ce, fun t => pf t, fun t => sf t, pull_continuous h (fun s => iteratedDeriv 4 (F s)) j⟩

def slab (p : PhasePath h θ) : SmoothSlab h :=
  restrictSlab (fun t x => (θ t x:ℂ)) (Complex.continuous_ofReal.comp p.cont)
    (fun t x => congrArg Complex.ofReal (p.periodic t x))
    (fun t => (Complex.ofRealCLM.contDiff.comp (p.smooth t)).of_le (by decide))
    (continuous_fourth p)

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.slab
