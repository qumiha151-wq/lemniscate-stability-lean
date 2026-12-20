import SolitonClassification.Sheets.LiftedMaps

/-! # Projection and constant shifts of the lifted equation -/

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
def addAngle (z : Frame) (r : ℝ) : Frame := (z.1,z.2+r)

variable {θ : ℝ} {a : Launch} {G : ReturnMap}

theorem Shot.project {v : Frame} (s : Shot θ a ⊤ v) :
    ∃ z, sampler.Solves force3 arena ⊤ a.1 a.2.1 z ∧ z 1=v.1 := by
  obtain ⟨z,k,rfl⟩ := s
  refine ⟨fun t => (z t).1,⟨congrArg Prod.fst k.init,k.domain,?_⟩,rfl⟩
  intro t b
  exact (k.derivative t b).fst

theorem Shot.add {v : Frame} (s : Shot θ a ⊤ v) (r : ℝ) :
    Shot θ (a.1,addAngle a.2 r) ⊤ (addAngle v r) := by
  obtain ⟨z,k,rfl⟩ := s
  exact ⟨fun t => addAngle (z t) r,⟨congrArg (fun w => addAngle w r) k.init,
    fun t u => k.domain t u,fun t u => (k.derivative t u).fst.prodMk
      ((k.derivative t u).snd.add_const r)⟩,rfl⟩

theorem Ready.spun (s : Ready θ a G) :
    ∀ᶠ r in 𝓝 (0:ℝ), G (a.1,addAngle a.2 r) ⊤=addAngle (G a ⊤) r := by
  have i : Tendsto (fun r => (a.1,addAngle a.2 r)) (𝓝 0) (𝓝 a) := by
    have k : Continuous (fun r => (a.1,addAngle a.2 r)) := by unfold addAngle;fun_prop
    simpa [addAngle] using k.tendsto 0
  filter_upwards [i.eventually s.here] with r j
  obtain ⟨_,u,w⟩ := j
  exact w.symm.trans ((s.here.self_of_nhds.add r).end_eq u)

theorem Ready.projects {F : MapFamily} (s : Ready θ a G) (v : ReturnsAt F (forget a)) :
    ∀ᶠ w in 𝓝 a, (G w ⊤).1=F (forget w) ⊤ := by
  filter_upwards [s.here,(forget_cd.continuous.tendsto a).eventually v.2.limit] with w o j
  obtain ⟨_,b,e⟩ := o.project
  exact e.symm.trans (j _ b)
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Ready.projects
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Ready.spun
