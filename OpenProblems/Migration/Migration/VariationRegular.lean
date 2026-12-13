import Migration.VariationJets
import Migration.VariationInputs
import Migration.VariationShiftSmooth

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

variable {H : ℝ}

/-- A common interval of true solutions. No continuity in the
parameter is required apart from the joint smoothness of the initial data. -/
def orbit (θ : ℝ → ℝ → ℝ → ℝ) : Family := fun z t => θ z.1 t z.2

theorem family_regular (h : 0≤H) {θ : ℝ → ℝ → ℝ → ℝ}
    (paths : ∀ s, PhasePath H (θ s))
    (initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2)) :
    Regular H (orbit θ) := by
  let d := fun z : Plane => shiftData z.2 ((paths z.1).datum 0)
  have sd : ContDiff ℝ ∞ d :=
    shifted_initial_smooth (f:=fun s => θ s 0) initial
      (fun s => (paths s).periodic 0) (fun s => (paths s).smooth 0)
  let W (z : Plane) : TimePath H := ⟨fun t => θ z.1 t z.2,
    (paths z.1).cont.comp (continuous_subtype_val.prodMk continuous_const)⟩
  refine ⟨W,contDiff_iff_contDiffAt.mpr ?_,fun _ _ => rfl⟩
  intro z
  obtain ⟨F,sm,agree⟩ := (paths z.1).smooth_read h z.2
  apply (sm.comp z sd.contDiffAt).congr_of_eventuallyEq
  filter_upwards [sd.continuous.continuousAt.eventually agree] with y hy
  exact ContinuousMap.ext fun t => (hy (θ y.1) (paths y.1) y.2 rfl t).symm

/-- A smooth translation orbit may also be used directly, without
introducing a second initial parameter. -/
theorem shifted_path_smooth (h : 0≤H) {θ : ℝ → ℝ → ℝ} (p : PhasePath H θ) :
    ∃ F : ℝ → History H, ContDiff ℝ ∞ F ∧
      ∀ a (t : Icc (0:ℝ) H), F a t = shiftData a (p.datum t) := by
  let d := fun a => shiftData a (p.datum 0)
  have sd : ContDiff ℝ ∞ d := shiftData_smooth (d:=p.datum 0)
    (Weighted.smooth_data_moments (fun x => (θ 0 x:ℂ))
      (fun x => congrArg Complex.ofReal (p.periodic 0 x))
      (Complex.ofRealCLM.contDiff.comp (p.smooth 0)))
  have repr (a : ℝ) : ∃ x : History H, ∀ t : Icc (0:ℝ) H, x t = shiftData a (p.datum t) := by
    obtain ⟨F,_,agree⟩ := p.smooth_history h a
    exact ⟨F (d a),agree.self_of_nhds θ p a rfl⟩
  choose G eq using repr
  refine ⟨G,contDiff_iff_contDiffAt.mpr ?_,eq⟩
  intro a
  obtain ⟨F,sm,agree⟩ := p.smooth_history h a
  apply (sm.comp a sd.contDiffAt).congr_of_eventuallyEq
  filter_upwards [sd.continuous.continuousAt.eventually agree] with y hy
  exact ContinuousMap.ext fun t => (eq y t).trans (hy θ p y rfl t).symm

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.family_regular
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.shifted_path_smooth
