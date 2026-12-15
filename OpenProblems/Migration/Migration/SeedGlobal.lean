import Migration.SeedInitial

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Flow AngleRecovery

/-- The flow is defined on every physical time slab. The initial
parameter is the prescribed angular coordinate, with speed eight. -/
def Orbit (a : ℝ) (B : SmoothPeriodicImmersion (Ioi 0)) (A : ℝ → ℝ → ℝ) : Prop :=
  B.period = period ∧ B.HasElasticNormalVelocity ∧ B.position 0 = curve27 a ∧
  ∀ T : ℝ, 0 < T → ElasticSlab (curve27 a) T B.position A

private theorem fixed_smooth (F : ℝ → ℝ → ℝ)
    (sm : ContDiff ℝ ∞ (Function.uncurry F)) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => F a p.2) :=
  sm.comp ((contDiff_const (c:=a)).prodMk contDiff_snd)

theorem Root.global {a : ℝ} (r : Root a) : ∃ B A, Orbit a B A := by
  have sf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => phi a p.2) :=
    fixed_smooth phi phi_smooth a
  obtain ⟨B,A,h⟩ := from_launch (γ:=fun _ => curve27 a) (r:=fun _ => 8)
    (f:=fun _ => phi a) sf contDiff_const contDiff_const (fun _ => by norm_num)
    (fun _ => (phi_reflected a).periodic) (fun _ => start_periodic a)
    (fun _ x => by simpa only [Complex.ofReal_ofNat] using r.velocity x)
  have w := (h.orbits 0).motion
  exact ⟨B 0,A 0,h.periods 0,h.elastic 0,(w 1 zero_lt_one).2.1,w⟩

theorem launch : ∃ a, Root a ∧ ContDiff ℝ ∞ (curve27 a) ∧
    Function.Periodic (curve27 a) period ∧
    (∀ x, speed (curve27 a) x = 8) ∧
    (∀ x, 1/100 ≤ (curve27 a x).im) ∧ ∃ B A, Orbit a B A := by
  obtain ⟨a,h⟩ := root_exists
  exact ⟨a,h,start_smooth a,start_periodic a,h.regular,h.above,h.global⟩

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Root.global
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.launch
