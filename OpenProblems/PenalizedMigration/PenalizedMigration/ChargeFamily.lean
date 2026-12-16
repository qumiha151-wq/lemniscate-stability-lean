import PenalizedMigration.ChargeFree
import PenalizedMigration.ChargeEquations

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open AngleRecovery.Parametric

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

structure Deformation (h : ℝ) (θ : ℝ → ℝ → ℝ)
    (A : ℝ → ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ) : Prop where
  phase : Regular h (orbit A)
  coeff : Regular h (scalarPath M)
  free : ∀ t ∈ Icc 0 h, A 0 t = θ t ∧ M 0 t = 0
  start : ∀ a, A a 0 = θ 0
  parameter : (fun a => M a 0) =ᶠ[𝓝 0] id
  smooth : ∀ a t, ContDiff ℝ ∞ (A a t)
  periodic : ∀ a t, Function.Periodic (A a t) period
  flow : ∀ a t, t ∈ Ioo 0 h →
    (∀ x, HasDerivAt (fun u => A a u x) (rate (A a t) (M a t) x) t) ∧
    HasDerivAt (M a) (-2*M a t*drift (A a t) (M a t)) t

/-- Perturb the free solution on its entire given interval. The parameter
can be chosen as the initial value of the dimensionless coefficient. -/
theorem deform (hh : 0<h) (p : PhasePath h θ) :
    ∃ A M, Deformation h θ A M := by
  let d := p.datum 0
  have mom : ∀ j, Summable (fun n => Weighted.weight j n * ‖d n‖) :=
    Weighted.smooth_data_moments (fun x => (θ 0 x:ℂ))
      (fun x => congrArg Complex.ofReal (p.periodic 0 x))
      (Complex.ofRealCLM.contDiff.comp (p.smooth 0))
  obtain ⟨m,cm,near,go⟩ := small_launch hh d ⟨_,free_solve hh p⟩
  let z := fun a => solve hh (start d (m a))
  let A := fun a => nativePhase hh (z a).1
  let M := fun a => amount hh (z a)
  have real (a : ℝ) : Solves hh (start (realData (θ 0) (p.periodic 0) (p.smooth 0)) (m a)) (z a) :=
    (go a).solved
  obtain ⟨r,k⟩ := regularity (z:=z) hh (smooth_shift hh d mom cm go)
  have smooth : ∀ a t, ContDiff ℝ ∞ (A a t) := angle_smooth hh r
  refine ⟨A,M,r,k,?_,fun a => (real a).initial.1,?_,smooth,
    fun a => angle_periodic hh (z a).1,fun a _ ht => (real a).derivatives (smooth a) ht⟩
  · have e : m 0 = 0 := near.self_of_nhds
    have zero : z 0 = ((slab p).spectrum,0) := by
      unfold z
      rw [e]
      exact (free_solve hh p).eq
    intro t ht
    constructor
    · funext s
      change (reconstructedAngle (z 0).1 (projIcc 0 h hh.le t) s).re = θ t s
      rw [zero,projIcc_of_mem hh.le ht,slab_angle]
      rfl
    · change ((z 0).2 0 (projIcc 0 h hh.le t)).re = _
      rw [zero]
      rfl
  · filter_upwards [near] with a ha
    exact (real a).initial.2.trans ha

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.deform
