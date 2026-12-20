import SolitonClassification.Mirror.ConjugateCurve

/-! # Exact transformation of the short support return under conjugation -/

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

namespace Conj
open ShapeMoments.Shooting

variable (p : Profile)

theorem position (s : ℝ) : (conjugate p).X s=conj (p.X s) := by
  simp [Profile.X,ClosedUnitFrenetCurve.lowBendingCurve,conjugate,conjugateCurve]

theorem related : Related (range p.X) (range (conjugate p).X) := by
  apply (Images.rates _ _).mpr
  exact ⟨true,0,1,one_ne_zero,fun t => by rw [zero_add,one_mul,one_mul,show ShapeMoments.Shooting.sign true= -1 from rfl,neg_one_mul];rfl⟩

theorem height : (conjugate p).H=p.H := conjugate_stress _ _

theorem angle : (conjugate p).rotation= -p.rotation := by
  change (∫ t in (0:ℝ)..p.c.period, -p.c.k t)=_
  rw [intervalIntegral.integral_neg];rfl

theorem changes : crossings (conjugate p).c.k=crossings p.c.k := by
  change crossings (-p.c.k)=_
  ext x
  simp only [crossings,mem_ofPred_eq,Pi.neg_apply,neg_eq_zero,neg_neg_iff_pos,
    neg_pos,or_comm]

theorem reflects {a : ℝ} (h : Branch.Returns p a) : Branch.Returns (conjugate p) (-a) := by
  obtain ⟨u,i,b,rfl⟩ := h
  have k : (conjugate p).A=p.A := congrArg Real.sqrt (height p)
  refine ⟨u,?_,?_,?_⟩
  · rw [support_iff _ i.positive,k]
    exact fun t => congrArg Neg.neg (i.k t)
  · rwa [changes,Profile.zerosOn,Profile.arcAt,Profile.arcAt,k]
  rw [Profile.totalTurn,Profile.totalTurn,k,←intervalIntegral.integral_neg]
  rfl

end Conj

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Conj.related
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Conj.reflects
