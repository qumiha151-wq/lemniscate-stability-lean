import PenalizedMigration.ChargeSystem
import PenalizedMigration.ChargeInverse

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ}

def source (h : ℝ) : Launch →L[ℝ] State h :=
  (heatLinear h).prodMap (heatLinear h)

def Solves (hh : 0<h) (d : Launch) (z : State h) : Prop :=
  residual hh system z = source h d

def Reachable (hh : 0<h) (d : Launch) : Prop := ∃ z, Solves hh d z

def solve (hh : 0<h) (d : Launch) : State h :=
  Function.invFun (residual hh system) (source h d)

variable {hh : 0<h} {d : Launch} {z w : State h}

theorem Solves.unique (p : Solves hh d z) (q : Solves hh d w) : z = w :=
  (instant_system h).injective hh (smooth_system h) (p.trans q.symm)

theorem Solves.eq (p : Solves hh d z) : solve hh d = z := by
  unfold solve
  rw [←(show residual hh system z = source h d from p)]
  exact Function.leftInverse_invFun ((instant_system h).injective hh (smooth_system h)) _

theorem Reachable.solved (p : Reachable hh d) : Solves hh d (solve hh d) := by
  obtain ⟨z,r⟩ := p
  rwa [r.eq]

theorem Reachable.near (p : Reachable hh d) :
    ContDiffAt ℝ ∞ (solve hh) d ∧ ∀ᶠ u in 𝓝 d, Reachable hh u := by
  obtain ⟨z,r⟩ := p
  have b := (instant_system h).inverse hh (smooth_system h) z
  rw [show residual hh system z = source h d from r] at b
  refine ⟨b.1.comp d (source h).contDiff.contDiffAt,?_⟩
  filter_upwards [(source h).continuous.continuousAt.eventually b.2] with u hu
  exact ⟨solve hh u,hu⟩

theorem Solves.fixed (p : Solves hh d z) :
    heat h d.1 + lift hh (phaseForce z) = z.1 ∧
    heat h d.2 + lift hh (chargeForce z) = z.2 := by
  have eq := (sub_eq_iff_eq_add.mp (show z - integrate hh (system z) = source h d from p)).symm
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem solves_of_fixed (hz : heat h d.1 + lift hh (phaseForce z) = z.1)
    (hw : heat h d.2 + lift hh (chargeForce z) = z.2) : Solves hh d z :=
  sub_eq_iff_eq_add.mpr (Prod.ext hz.symm hw.symm)

def shiftLaunch (a : ℝ) (d : Launch) := (shiftData a d.1,shiftData a d.2)
def reflectLaunch (d : Launch) := (reflectData d.1,reflectData d.2)

theorem Solves.shifted (p : Solves hh d z) (a : ℝ) : Solves hh (shiftLaunch a d) (shift a z) := by
  apply solves_of_fixed
  · change heat h (shiftData a d.1) + _ = shiftSpectrum a z.1
    rw [←(laws h).1.translate,←shift_lift,←shift_heat,←shift_add,p.fixed.1]
  · change heat h (shiftData a d.2) + _ = shiftSpectrum a z.2
    rw [←(laws h).2.translate,←shift_lift,←shift_heat,←shift_add,p.fixed.2]

theorem Solves.reflected (p : Solves hh d z) : Solves hh (reflectLaunch d) (conjugate z) := by
  apply solves_of_fixed
  · change heat h (reflectData d.1) + _ = reflect z.1
    rw [←(laws h).1.real,←reflect_lift,←reflect_heat,←reflect_add,p.fixed.1]
  · change heat h (reflectData d.2) + _ = reflect z.2
    rw [←(laws h).2.real,←reflect_lift,←reflect_heat,←reflect_add,p.fixed.2]

theorem Solves.real (p : Solves hh d z) (sym : reflectLaunch d = d) : conjugate z = z :=
  (sym ▸ p.reflected : Solves hh d (conjugate z)).unique p

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Solves.unique
#print axioms MigrationGeometry.RestartDuhamel.Charge.Reachable.near
#print axioms MigrationGeometry.RestartDuhamel.Charge.Solves.shifted
#print axioms MigrationGeometry.RestartDuhamel.Charge.Solves.real
