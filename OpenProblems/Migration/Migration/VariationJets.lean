import Migration.VariationHistory
import Migration.VariationCurry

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

abbrev Plane := ℝ × ℝ
abbrev Family := Plane → ℝ → ℝ
abbrev TimePath (H : ℝ) := C(Icc (0:ℝ) H, ℝ)

/-- All parameter and space derivatives are controlled uniformly in time,
up to and including both endpoints. -/
def Regular (H : ℝ) (F : Family) : Prop :=
  ∃ W : Plane → TimePath H, ContDiff ℝ ∞ W ∧
    ∀ (z : Plane) (t : Icc (0:ℝ) H), W z t = F z t

def Rate (H : ℝ) (F G : Family) : Prop :=
  ∀ z : Plane, ∀ t ∈ Ioo 0 H, HasDerivAt (F z) (G z t) t

/-- Time derivatives are recorded on the interior, with continuous values
and all parameter derivatives extending to the endpoints. -/
def Jets (H : ℝ) : ℕ → Family → Prop
  | 0,F => Regular H F
  | n+1,F => Regular H F ∧ ∃ G, Rate H F G ∧ Jets H n G

variable {H : ℝ} {n : ℕ} {F G : Family}

theorem Jets.regular (p : Jets H n F) : Regular H F := by
  cases n with
  | zero => exact p
  | succ => exact p.1

theorem Regular.continuous_joint (p : Regular H F) :
    Continuous (fun z : Plane × Icc (0:ℝ) H => F z.1 z.2) := by
  obtain ⟨W,sm,rep⟩ := p
  exact ((sm.continuous.comp continuous_fst).eval continuous_snd).congr (fun z => rep z.1 z.2)

theorem Regular.continuous_time (p : Regular H F) (z : Plane) :
    ContinuousOn (F z) (Icc 0 H) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (p.continuous_joint.comp (continuous_const.prodMk continuous_id))

/-- A derivative of the parameter field, in the direction v. -/
def partialAlong (v : Plane) (F : Family) : Family :=
  fun z t => fderiv ℝ (fun a => F a t) z v

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Regular.continuous_joint
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Regular.continuous_time
