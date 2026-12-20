import SolitonClassification.Cycles.ReturningCycle

/-! # The actual three coordinates along an arbitrary monotone phase chart -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {p : Profile} (g : p.slow.Chart)

def bodyAt (s : ℝ) : Body :=
  (((Profile.viewArc g).x (g.time s),(Profile.viewArc g).y (g.time s)),p.slow.w (g.time s))

theorem body_formula (s : ℝ) :
    bodyAt g s=((p.along (g.time s)/√(p.slow.w (g.time s)),
      p.across (g.time s)/√(p.slow.w (g.time s))),p.slow.w (g.time s)) := by
  rw [bodyAt,Profile.view_x,Profile.view_y]

theorem sampled_period {v : ℝ} {m : ℕ} (r : p.Runs g v m) :
    Function.Periodic (bodyAt g) (m*p.slow.step) := by
  intro s
  rw [body_formula,body_formula,r.translate,p.along_period r.lap _,p.across_period r.lap _,
    p.w_period r.lap _]

theorem body_recover {s t : ℝ} (b : bodyAt g t=bodyAt g s) :
    p.slow.w (g.time t)=p.slow.w (g.time s) ∧
      p.along (g.time t)=p.along (g.time s) ∧ p.across (g.time t)=p.across (g.time s) := by
  rw [body_formula,body_formula,Prod.mk.injEq,Prod.mk.injEq] at b
  obtain ⟨⟨x,y⟩,w⟩ := b
  rw [w] at x y
  have k := (Real.sqrt_pos.mpr (g.live (g.time s))).ne'
  exact ⟨w,(div_left_inj' k).mp x,(div_left_inj' k).mp y⟩

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.sampled_period
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.body_recover
