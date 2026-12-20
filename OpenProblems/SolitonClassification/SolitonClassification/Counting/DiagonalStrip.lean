import SolitonClassification.Counting.HitReduction

/-! # The entire zeroth strip contains only the ordinary diagonal -/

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

namespace Counting
open Series

variable {N r : ℕ} {p : Profile} (g : p.slow.Chart)

theorem arc_translate (d r x : ℝ) :
    arcPoint g (windowTime p r+d) x=arcPoint g d (x+r) := by
  rw [arcPoint,arcPoint,arcTime,arcTime,time_add,add_assoc]

theorem Visit.diagonal (v : Visit N 0 r) :
    ∀ᶠ n in atTop, ∀ x y, v.Hit n x y → -y=x+span := by
  apply v.reduce_hits
  intro φ f x y u w h j l m
  let z := v.sub f
  have q (n : ℕ) : arcPoint (z.s.g n) (z.first n) (x n)=
      arcPoint (z.s.g n) (z.first n) (-y n-span) := by
    have d : z.s.meet z.first z.second n (x n) (y n) := (h n).2.2
    rw [z.second_zero] at d
    change _=arcPoint _ (windowTime (z.s.p n) span+z.launch n) _
    rw [arc_translate,sub_add_cancel]
    exact d
  have i := z.pair.left.one_sheet (x:=x) (y:=fun n => -y n-span) j l
    (m.neg.sub_const span) (Eventually.of_forall q)
  exact i.mono fun n k => sub_eq_iff_eq_add.mp (Eq.symm k)

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.diagonal
