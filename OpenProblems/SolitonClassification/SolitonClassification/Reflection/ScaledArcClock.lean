import SolitonClassification.Reflection.UniformSpeed

/-! # A global arclength parameter for the limiting ellipse -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Timing
open Axes Oval

def time (a : ℝ) := cumulative (density a)
def phaseAt (a : ℝ) := Function.invFun (time a)
def angleAt (a τ : ℝ) := anomaly a (quarterMass a*phaseAt a τ)
def path (a τ : ℝ) := Oval.ellipse a (angleAt a τ)

theorem time_zero (a : ℝ) : time a 0=0 := by simp [time,cumulative]

variable {a : ℝ} (i : a∈Ioo (0:ℝ) 1)
include i

theorem time_d (t : ℝ) : HasDerivAt (time a) (density a t) t := cumulative_d (density_c i.1) t

theorem time_iso : ∃ g : ℝ ≃o ℝ, ∀ t, g t=time a t :=
  real_clock (time_d i) (quarterMass_pos a) (lower i)

omit i in
theorem phase_inverse {g : ℝ ≃o ℝ} (e : ∀ x, g x=time a x) : phaseAt a=g.symm := by
  funext y
  apply g.injective
  rw [g.apply_symm_apply,e]
  apply Function.invFun_eq
  exact ⟨g.symm y,(e _).symm.trans (g.apply_symm_apply _)⟩

theorem time_phase (τ : ℝ) : time a (phaseAt a τ)=τ := by
  obtain ⟨g,k⟩ := time_iso i
  rw [phase_inverse k,←k,g.apply_symm_apply]

theorem phase_time (t : ℝ) : phaseAt a (time a t)=t := by
  obtain ⟨g,k⟩ := time_iso i
  rw [phase_inverse k,←k,g.symm_apply_apply]

theorem phase_d (τ : ℝ) : HasDerivAt (phaseAt a) (density a (phaseAt a τ))⁻¹ τ := by
  obtain ⟨g,k⟩ := time_iso i
  rw [phase_inverse k]
  apply HasDerivAt.of_local_left_inverse g.symm.continuous.continuousAt (time_d i _)
    ((quarterMass_pos a).trans_le (lower i _)).ne'
  exact Eventually.of_forall fun y => (k _).symm.trans (g.apply_symm_apply y)

theorem path_time (t : ℝ) : path a (time a t)=Oval.trace a t := by
  rw [path,angleAt,phase_time i];rfl

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.time_phase
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.phase_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.path_time
