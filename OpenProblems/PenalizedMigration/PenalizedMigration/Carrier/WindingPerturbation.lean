import PenalizedMigration.Carrier.WindingTrace

/-! # Small scalar perturbations of any smooth real admissible trace at fixed winding -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h} {m : ℝ} {z w : State h} {d : Launch}

open Parametric
variable {f : ℝ → ℝ} {pf : Function.Periodic f period} {sf : ContDiff ℝ ∞ f}

theorem perturb (b : Solution hh m (start (realData f pf sf) 0) z) :
    ∃ (Z : ℝ → State h) (μ : ℝ → ℝ), μ =ᶠ[𝓝 0] id ∧ Z 0 = z ∧
      (∀ a, Solution hh m (start (realData f pf sf) (μ a)) (Z a)) ∧
      Regular h (orbit (fun a => nativePhase hh (Z a).1)) ∧
      Regular h (scalarPath (fun a => amount hh (Z a))) ∧
      (∀ a t, ContDiff ℝ ∞ (nativePhase hh (Z a).1 t)) ∧
      (∀ a, nativePhase hh (Z a).1 0 = f ∧ amount hh (Z a) 0 = μ a) ∧
      ∀ a, conjugate (Z a) = Z a := by
  let D := realData f pf sf
  have mom : ∀ j : ℕ, Summable (fun n => Weighted.weight j n * ‖D n‖) :=
    Weighted.smooth_data_moments (fun x => (f x:ℂ)) (fun x => congrArg Complex.ofReal (pf x))
      (Complex.ofRealCLM.contDiff.comp sf)
  obtain ⟨μ,cm,e,q⟩ := small hh D ⟨z,b⟩
  let Z := fun a => branch hh m (start D (μ a))
  have t (a : ℝ) : Solution hh m (start (realData f pf sf) (μ a)) (Z a) := (q a).solved
  obtain ⟨r,k⟩ := regularity (z := Z) hh (branch_smooth hh D mom cm q)
  refine ⟨Z,μ,e,?_,t,r,k,angle_smooth hh r,fun a => (t a).initial,?_⟩
  · have j : μ 0 = 0 := e.self_of_nhds
    unfold Z
    rw [j]
    exact b.eq
  exact fun a => (t a).real (start_real _ (data_symm f pf sf) _)

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.perturb
