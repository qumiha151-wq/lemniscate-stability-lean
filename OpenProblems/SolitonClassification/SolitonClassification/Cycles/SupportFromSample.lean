import SolitonClassification.Cycles.BodyReadingClock

/-! # A single equality at equal fast phase is an exact support period -/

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

theorem scene_match {m : ℕ} {s : ℝ}
    (b : bodyAt g (s+m*p.slow.step)=bodyAt g s) :
    sceneData p (p.arcAt (g.time (s+m*p.slow.step))) 1 1 0=
    sceneData p (p.arcAt (g.time s)) 1 1 0 := by
  obtain ⟨w,x,y⟩ := body_recover g b
  have h : p.slow.m (g.time (s+m*p.slow.step))=p.slow.m (g.time s) := by
    rw [g.position,g.position,Phased.translate_wave,(M_p.nat_mul m) _]
  have v : p.slow.v (g.time (s+m*p.slow.step))=p.slow.v (g.time s) := by
    rw [g.velocity,g.velocity,Phased.translate_wave,(V_p.nat_mul m) _]
  obtain ⟨a,c,d,e⟩ := p.recover_coordinates (g.live _) (g.live _) h v w x y
  simp [sceneData,a,c,d,e]

theorem support_from_sample {m : ℕ} (i : 0<m) {s : ℝ}
    (b : bodyAt g (s+m*p.slow.step)=bodyAt g s) :
    p.SupportLap (g.time (s+m*p.slow.step)-g.time s) := by
  have j := g.time.strictMono (lt_add_of_pos_right s
    (mul_pos (show (0:ℝ)<m by exact_mod_cast i) p.slow.step_pos))
  rw [support_iff p (sub_pos.mpr j)]
  intro x
  have e := (scene_base _ _).unique (scene_base _ _) (scene_match g b) (x-p.arcAt (g.time s))
  have y := congrArg (fun z : QuadState => z.1.1) e
  simp only [sceneData,one_mul,add_sub_cancel] at y
  convert y using 2
  unfold Profile.arcAt
  ring

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.scene_match
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.support_from_sample
