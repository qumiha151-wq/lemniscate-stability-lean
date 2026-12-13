import Migration.VariationSpace
import Migration.VariationJoint
import Migration.VariationSpatialIntegral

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

variable {H : ℝ} {n : ℕ} {F : Family}

def angleAt (F : Family) (z : Plane) (t : ℝ) := fun x => F (z.1,x) t

def stressAt (F : Family) : Family := fun z t => stress (angleAt F z t) z.2

def stressPrimitive (F : Family) : Family := fun z t => integralStress (angleAt F z t) z.2

theorem Jets.stress (p : Jets H n F) : Jets H n (stressAt F) :=
  ((p.jetX 2).pow 2).sub (((p.jetX 1).pow 4).div_const 2)

theorem Jets.primitive_stress (p : Jets H n F) : Jets H n (stressPrimitive F) :=
  (p.stress.sub p.stress.meanXParam).primitiveX

theorem Jets.neg (p : Jets H n F) : Jets H n (fun z t => -F z t) := by
  simpa only [zero_sub] using (Jets.const H n 0).sub p

/-- All time orders available for the phase are also available for its
right hand side. Spatial differentiation does not lower the time order. -/
theorem Jets.phase_rate (p : Jets H n F) :
    Jets H n (fun z t => phaseRate (angleAt F z t) z.2) :=
  (((p.jetX 4).neg).sub (((Jets.const H n (5/2)).mul
    ((p.jetX 1).pow 2)).mul (p.jetX 2))).add
      ((p.jetX 1).mul (p.primitive_stress.sub p.primitive_stress.meanXParam))

variable {θ : ℝ → ℝ → ℝ → ℝ}

theorem family_jets (h : 0≤H) (paths : ∀ s, PhasePath H (θ s))
    (initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2)) (m : ℕ) :
    Jets H m (orbit θ) := by
  have reg := family_regular h paths initial
  induction m with
  | zero => exact reg
  | succ m ih =>
    exact ⟨reg,_,fun z t ht => (paths z.1).rate t ht z.2,ih.phase_rate⟩

/-- Genuine joint regularity in the launch parameter, spatial coordinate
and native time. No joint regularity of the family of solutions is assumed. -/
theorem family_smooth (h : 0≤H) (paths : ∀ s, PhasePath H (θ s))
    (initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2)) :
    ContDiffOn ℝ ∞ (fun z : Plane × ℝ => θ z.1.1 z.2 z.1.2)
      ((univ : Set Plane) ×ˢ Ioo 0 H) :=
  joint_smooth (family_jets h paths initial)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.family_jets
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.family_smooth
