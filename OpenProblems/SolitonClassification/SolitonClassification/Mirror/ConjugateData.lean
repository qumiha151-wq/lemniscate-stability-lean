import SolitonClassification.Mirror.LabelThreshold

/-! # Reflection preserves the counting data and the nonshort condition -/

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
variable (p : Profile)

theorem stress (s : ℝ) : relativeStress (conjugate p) s=relativeStress p s := by
  rw [relativeStress,relativeStress,height,show (conjugate p).c=conjugateCurve p.c from rfl,
    conjugate_stress]

theorem floor : (conjugate p).minimumStress=p.minimumStress := by
  by_contra i
  exact Images.distinct i (related p).symm

theorem counted {N M : ℕ} (c : Counted N M p) : Counted N M (conjugate p) := by
  refine ⟨by rw [angle,abs_neg,c.winding],fun s => ?_⟩
  rw [changes];exact c.count s

theorem nonshort (v : ¬p.TwoRoots) : ¬(conjugate p).TwoRoots := by
  rintro ⟨u,i,k⟩
  have a : (conjugate p).A=p.A := congrArg Real.sqrt (height p)
  have j := (support_iff _ i.positive).mp i
  rw [a] at j
  apply v
  refine ⟨u,(support_iff _ i.positive).mpr (fun t => neg_injective (j t)),?_⟩
  rwa [changes,Profile.zerosOn,Profile.arcAt,Profile.arcAt,a] at k

theorem mirror {s : ℝ} (m : MirrorPoint p.X s) : MirrorPoint (conjugate p).X s := by
  rw [mirror_iff_even]
  exact fun t => congrArg Neg.neg (m.even t)

end Conj

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Conj.floor
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Conj.counted
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Conj.nonshort
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Conj.mirror
