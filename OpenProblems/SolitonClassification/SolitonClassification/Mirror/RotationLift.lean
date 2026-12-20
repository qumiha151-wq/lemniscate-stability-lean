import SolitonClassification.Mirror.MirrorLift

/-! # An image rotation acts by a shift in the half-open geometric period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

open ShapeMoments.Shooting

def rotations (p : Profile) := {z : ℂ | ∃ b, MapsImage p p false z b}

theorem realize_spin {p : Profile} {z : ℂ} {s : ℝ} (u : z≠0)
    (e : ∀ t, p.X (t+s)=z*p.X t) : z∈rotations p := by
  refine ⟨0,image_of_label (s:= -s) (r:=1) u one_ne_zero ?_⟩
  funext t
  have y := e (-s+t)
  rw [show -s+t+s=t by ring] at y
  simpa only [Function.comp_apply,sim,mirror,Bool.false_eq_true,↓reduceIte,label,one_mul,
    add_zero] using y

theorem rotation_lift {p : Profile} {z : ℂ} (v : p.rotation≠0) (e : z∈rotations p) :
    ∃ s∈Ico 0 p.c.period, Function.Periodic p.c.k s ∧ ∀ t, p.X (t+s)=z*p.X t := by
  obtain ⟨b,w⟩ := e
  obtain ⟨_,s,l,d⟩ := self_lift w v
  have b₀ := w.center
  have h : Function.Periodic p.c.k s := by
    intro x
    have k := d.law x
    simpa [sense,ShapeMoments.Shooting.sign,add_comm] using k.symm
  obtain ⟨m,r,_⟩ := existsUnique_add_zsmul_mem_Ico p.c.period_pos (-s) 0
  rw [zero_add] at r
  refine ⟨_,r,h.neg.add_period (p.c.periodic_k.zsmul m),fun t => ?_⟩
  rw [←add_assoc,(Images.periodic p).zsmul m]
  have y := congrFun l (t+ -s)
  simp only [Function.comp_apply,sim,mirror,Bool.false_eq_true,↓reduceIte,
    b₀,add_zero,label,sense,ShapeMoments.Shooting.sign,one_mul] at y
  rwa [show s+(t+ -s)=t by ring] at y

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.rotation_lift
