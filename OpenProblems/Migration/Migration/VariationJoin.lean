import Migration.VariationRestart
import Migration.VariationClamped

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

abbrev History (H : ℝ) := C(Icc (0:ℝ) H, Data)

variable {D H : ℝ} {θ : ℝ → ℝ → ℝ}

/-- This map adds the new increment after time v. It is defined even
off the subset of exact histories, where matching endpoints is unavailable. -/
def advance (S : LaunchStep D) (v : Icc (0:ℝ) H) (X : History H) : History H :=
  X + clampPath S.pos.le (v:ℝ) (tracePath (S.solve (X v))) - flatData H (X v)

theorem advance_smooth (S : LaunchStep D) (v : Icc (0:ℝ) H)
    {X : History H} (b : ‖X v‖ < D+1) : ContDiffAt ℝ ∞ (advance S v) X := by
  have ev := (atTime_smooth v).contDiffAt (x:=X)
  have s := (S.solve_smooth b).comp X ev
  have t := (tracePath_smooth S.h).contDiffAt.comp X s
  have c := (clampPath_smooth H S.pos.le (v:ℝ)).contDiffAt.comp X t
  exact (contDiffAt_id.add c).sub ((flatData_smooth H).contDiffAt.comp X ev)

/-- Agreement on a prefix, continued by its right endpoint. -/
def PhasePath.records (p : PhasePath H θ) (a v : ℝ) (X : History H) :=
  ∀ t : Icc (0:ℝ) H, X t = shiftData a (p.datum (min (t:ℝ) v))

theorem PhasePath.records.advance {p : PhasePath H θ} {a : ℝ}
    {v : Icc (0:ℝ) H} {X : History H} (recX : p.records a v X)
    (S : LaunchStep D) (b : ‖X v‖ < D+1) :
    p.records a (min H ((v:ℝ)+S.h)) (advance S v X) := by
  have eq : X v = shiftData a (p.datum v) := by rw [recX v,min_self]
  have bound := b
  rw [eq] at bound
  intro t
  let u := projIcc 0 S.h S.pos.le ((t:ℝ)-v)
  have current : (v:ℝ)+u ≤ H := by
    rw [show (u:ℝ)=max 0 (min S.h ((t:ℝ)-v)) from rfl,add_max,add_zero]
    apply max_le v.property.2
    linarith only [min_le_right S.h ((t:ℝ)-v),t.property.2]
  change X t + tracePath (S.solve (X v)) u - X v = _
  rw [eq,p.step_data S v.property a bound u current,recX t,
    ←min_assoc,min_eq_left t.property.2]
  rcases le_total (t:ℝ) v with l|l
  · have zero : (u:ℝ) = 0 := by
      change max 0 (min S.h ((t:ℝ)-v)) = 0
      exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr l))
    rw [zero,add_zero,add_sub_cancel_right,min_eq_left l,
      min_eq_left (l.trans (le_add_of_nonneg_right S.pos.le))]
  · have uu : (v:ℝ)+u = min (t:ℝ) ((v:ℝ)+S.h) := by
      change (v:ℝ) + max 0 (min S.h ((t:ℝ)-v)) = _
      rw [max_eq_right (le_min S.pos.le (sub_nonneg.mpr l)),add_min,
        add_sub_cancel,min_comm]
    rw [min_eq_right l,uu,add_sub_cancel_left]

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.advance_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.records.advance
