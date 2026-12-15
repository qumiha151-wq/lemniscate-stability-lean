import Migration.SeedGlobal
import Migration.SeedLabel
import Migration.SeedUnique

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Panel Flow

variable {a : ℝ} {P : ℕ → Panel} {k : ℕ → ℝ}

/-- The endpoint tests specialize to just one height inequality, at
the terminal slice. Only the initial coefficients and base point
are compared with the explicit launch data. -/
structure Arrives (P : ℕ → Panel) (a : ℝ) : Prop where
  start_radius : (P 453).ρ (P 453).S = 8
  phase : (P 453).f (P 453).S = phi a
  start_point : (P 453).b (P 453).S = anchor
  finish_radius : (P 0).ρ 0 ≤ 19/2
  below : ∀ x, ((P 0).Y 0 x).im ≤ -(7/1000)

theorem Arrives.launch_eq (e : Arrives P a) :
    (P 453).Y (P 453).S = curve27 a := by
  funext x
  simp only [Y,curve27,rawCurve,centreDir,e.phase,e.start_radius,e.start_point]

theorem Arrives.ends (e : Arrives P a) (r : Root a) : Ends P 453 := by
  refine ⟨e.finish_radius,e.below,fun x => ?_⟩
  rw [e.launch_eq]
  exact lt_of_lt_of_le (by norm_num) (r.above x)

/-- Fully specified initial curve. Only the reference path remains
as a hypothesis; no quantitative properties of a true solution are used. -/
theorem Root.crossing (r : Root a) (h : MirrorPath P k) (e : Arrives P a) :
    ∃ T, 0 < T ∧ ∃ B A, Orbit a B A ∧ (∀ x, 1/100 ≤ (B.position 0 x).im) ∧
      ∀ x, (B.position T x).im < -(1/1000) := by
  obtain ⟨t,B,p,v,eq,flow,_,endpt⟩ := h.migration (e.ends r)
  rw [r.label e.phase,e.launch_eq,Function.comp_id] at eq
  rw [eq] at flow
  exact ⟨_,t,B,(P 453).run.A (P 453).S,⟨p,v,eq,flow⟩,by rw [eq];exact r.above,endpt⟩

/-- The exact initial curve requires no choice of a numerical zero. -/
theorem exact_seed : ∃! a, Root a ∧ ContDiff ℝ ∞ (curve27 a) ∧
    Function.Periodic (curve27 a) period ∧ (∀ x, speed (curve27 a) x = 8) ∧
    (∀ x, 1/100 ≤ (curve27 a x).im) ∧ ∃ B A, Orbit a B A := by
  obtain ⟨a,r,h⟩ := launch
  exact ⟨a,⟨r,h⟩,fun _ g => g.1.unique r⟩

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Arrives.launch_eq
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Arrives.ends
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Root.crossing
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.exact_seed
