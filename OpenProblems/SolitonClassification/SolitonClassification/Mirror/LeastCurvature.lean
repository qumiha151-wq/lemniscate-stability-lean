import SolitonClassification.Mirror.RotationLift

/-! # Existence of a least positive curvature period without stress or winding assumptions -/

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

def Times (p : Profile) := {t : ℝ | 0<t ∧ Function.Periodic p.c.k t}

theorem curvature_gap (p : Profile) : ∃ a : ℝ, 0<a ∧ ∀ t∈Times p, a≤t := by
  have n : ∃ x, p.c.v x≠0 := by
    by_contra! h
    exact p.varies ⟨p.c.k 0,fun t => is_const_of_deriv_eq_zero
      (fun s => (p.c.dk s).differentiableAt) (fun s => ((p.c.dk s).deriv.trans (h s))) t 0⟩
  obtain ⟨x,d⟩ := n
  have k : ∀ᶠ y in 𝓝[≠] x, p.c.k y≠p.c.k x := (p.c.dk x).eventually_ne d
  obtain ⟨a,u,v⟩ := Metric.mem_nhdsWithin_iff.mp k
  refine ⟨a,u,fun t b => ?_⟩
  by_contra! w
  have e : x+t∈Metric.ball x a := by
    rwa [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos b.1]
  exact v ⟨e,(lt_add_of_pos_right x b.1).ne'⟩ (b.2 x)

theorem least_exists (p : Profile) : ∃ L, IsLeast (Times p) L := by
  obtain ⟨a,i,h⟩ := curvature_gap p
  let C := Icc a p.c.period ∩ {t | Function.Periodic p.c.k t}
  have y : IsClosed {t | Function.Periodic p.c.k t} := by
    rw [show {t | Function.Periodic p.c.k t}=⋂ x, {t | p.c.k (x+t)=p.c.k x} by
      ext t;simp [Function.Periodic]]
    exact isClosed_iInter fun x => isClosed_eq
      (p.curvature_cont.comp (continuous_const.add continuous_id')) continuous_const
  have e : p.c.period∈Times p := ⟨p.c.period_pos,p.c.periodic_k⟩
  have k : IsCompact C := isCompact_Icc.inter_right y
  have b : p.c.period∈C := ⟨⟨h _ e,le_rfl⟩,e.2⟩
  obtain ⟨t,r,m⟩ := k.exists_isMinOn ⟨_,b⟩ continuousOn_id
  refine ⟨t,⟨i.trans_le r.1.1,r.2⟩,fun s v => ?_⟩
  rcases le_total s p.c.period with j|j
  · exact m (show s∈C from ⟨⟨h _ v,j⟩,v.2⟩)
  exact r.1.2.trans j

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.least_exists
