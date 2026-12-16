import PenalizedMigration.ChargeSolution
import Migration.VariationShiftSmooth
import Migration.VariationCutoff

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ}

def unitData : Data := lp.single 1 0 (1:ℂ)

theorem unit_at : unitData 0 = 1 := lp.single_apply_self .. 

theorem unit_off {n : ℤ} (hn : n ≠ 0) : unitData n = 0 := lp.single_apply_ne _ _ _ hn

def start (d : Data) (m : ℝ) : Launch := (d,m • unitData)

theorem start_zero (d : Data) (m : ℝ) : (start d m).2 0 = (m:ℂ) := by
  change m • unitData 0 = _
  rw [unit_at,Complex.real_smul,mul_one]

theorem start_shift (d : Data) (m a : ℝ) :
    shiftLaunch a (start d m) = start (shiftData a d) m := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  funext n
  change Field.wave n a*(m • unitData n) = m • unitData n
  by_cases e : n=0
  · simp [e,Field.wave]
  · simp [unit_off e]

theorem start_real (d : Data) (sym : reflectData d=d) (m : ℝ) :
    reflectLaunch (start d m) = start d m := by
  refine Prod.ext sym ?_
  apply Subtype.ext
  funext n
  change conj (m • unitData (-n)) = m • unitData n
  by_cases e : n=0
  · simp [e,unit_at,Complex.real_smul]
  · simp [unit_off e,unit_off (neg_ne_zero.mpr e)]

theorem start_smooth (d : Data) : ContDiff ℝ ∞ (start d) :=
  contDiff_const.prodMk (contDiff_id.smul contDiff_const)

theorem launch_smooth (d : Data) (mom : ∀ j : ℕ, Summable (fun n => Weighted.weight j n * ‖d n‖))
    {m : ℝ → ℝ} (cm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (fun u : ℝ × ℝ => shiftLaunch u.2 (start d (m u.1))) := by
  simp only [start_shift]
  exact ((shiftData_smooth mom).comp contDiff_snd).prodMk
    ((cm.comp contDiff_fst).smul contDiff_const)

theorem small_launch (hh : 0<h) (d : Data) (base : Reachable hh (start d 0)) :
    ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧ m =ᶠ[𝓝 0] id ∧
      ∀ a, Reachable hh (start d (m a)) := by
  have go : ∀ᶠ a in 𝓝 (0:ℝ), Reachable hh (start d a) :=
    (start_smooth d).continuous.continuousAt.eventually base.near.2
  obtain ⟨m,sm,r,e⟩ := Parametric.local_cutoff (J:={a | Reachable hh (start d a)}) go
  exact ⟨m,sm,e,r⟩

theorem smooth_shift (hh : 0<h) (d : Data)
    (mom : ∀ j : ℕ, Summable (fun n => Weighted.weight j n * ‖d n‖))
    {m : ℝ → ℝ} (cm : ContDiff ℝ ∞ m) (go : ∀ a, Reachable hh (start d (m a))) :
    ContDiff ℝ ∞ (fun u : ℝ × ℝ => shift u.2 (solve hh (start d (m u.1)))) := by
  let L := fun u : ℝ × ℝ => shiftLaunch u.2 (start d (m u.1))
  have ok (u : ℝ × ℝ) : Reachable hh (L u) := ⟨_,(go u.1).solved.shifted u.2⟩
  have sc : ContDiff ℝ ∞ (solve hh ∘ L) :=
    contDiff_iff_contDiffAt.mpr fun u => (ok u).near.1.comp u (launch_smooth d mom cm).contDiffAt
  have eq : solve hh ∘ L = (fun u : ℝ × ℝ => shift u.2 (solve hh (start d (m u.1)))) :=
    funext (fun u => ((go u.1).solved.shifted u.2).eq)
  rwa [eq] at sc

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.start_real
#print axioms MigrationGeometry.RestartDuhamel.Charge.small_launch
#print axioms MigrationGeometry.RestartDuhamel.Charge.smooth_shift
