import SolitonClassification.Sheets.PlaneProjection

/-! # Plane coincidences and first derivatives in the phase clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
variable {p : Profile} (g : p.slow.Chart)

def arclength (t : ℝ) := p.arcAt (g.time t)

theorem draw_eq (a s t : ℝ) :
    draw (frameAt g a s)=draw (frameAt g a t) ↔
      p.X (arclength g s)=p.X (arclength g t) := by
  rw [frame_read,frame_read,mul_right_inj' (rigid_ne _ _)]
  exact div_left_inj' (show (p.A:ℂ)≠0 by exact_mod_cast p.Ap.ne')

theorem arclength_order : StrictMono (arclength g) := by
  intro x y i
  exact add_lt_add_right (mul_lt_mul_of_pos_left (g.time.strictMono i) p.Ap) p.o

theorem arclength_range : Function.Surjective (arclength g) := by
  intro x
  refine ⟨g.time.symm ((x-p.o)/p.A),?_⟩
  rw [arclength,g.time.apply_symm_apply,Profile.arcAt,mul_div_cancel₀ _ p.Ap.ne',
    add_sub_cancel]

theorem arclength_period {M : ℕ} (k : p.Runs g p.length M) (s : ℝ) :
    arclength g (s+Cycles.duration p M)=arclength g s+p.c.period := by
  simp only [arclength,Cycles.duration,k.translate,Profile.arcAt,mul_add,Profile.length,
    mul_div_cancel₀ _ p.Ap.ne',add_assoc]

theorem plane_velocity (a s : ℝ) :
    HasDerivAt (fun t => draw (frameAt g a t))
      ((p.slow.speed (g.time s))⁻¹ • (rigid p a*p.T (arclength g s))) s := by
  simp_rw [frame_read]
  exact ((p.slow.dY (g.time s)).const_mul (rigid p a)).scomp s (g.time_d s)
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.draw_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.plane_velocity
