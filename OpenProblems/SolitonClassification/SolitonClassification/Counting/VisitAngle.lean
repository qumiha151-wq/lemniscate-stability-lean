import SolitonClassification.Counting.OrdinaryAngle

/-! # Every hit in a fixed return strip has a sharp positive normalized sine limit. -/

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

variable {N k r : ℕ} {x y : ℕ → ℝ}

def multiplier (N r : ℕ) (H : ℝ) :=
  if (r:ℝ)/N=1/2 then twoThirds H else 1

namespace Visit
variable (v : Visit N k r)

theorem phases (i : 0<k) {u : ℝ} (l : label u=r/(N:ℝ))
    (h : ∀ᶠ n in atTop, v.Hit n (x n) (y n)) :
    Tendsto x atTop (𝓝 u) ∧ Tendsto y atTop (𝓝 u) := by
  constructor <;> intro I w
  · exact ((v.concentrate i l w).and h).mono fun _ j => (j.1 _ _ j.2).1
  · exact ((v.concentrate i l w).and h).mono fun _ j => (j.1 _ _ j.2).2

theorem angle (i : 0<k) (h : ∀ᶠ n in atTop, v.Hit n (x n) (y n)) :
    ∃ L, 0<L ∧ Tendsto (fun n => multiplier N r (v.s.H n)*
      sine v.s v.first v.second n (x n) (y n)) atTop (𝓝 L) := by
  have R := v.turns.round_return v.index i v.residue_eq
  obtain ⟨u,⟨a,l⟩,_⟩ := label_exists (v.turns.interior v.index i v.residue_eq)
  obtain ⟨b,c⟩ := v.phases i l h
  by_cases e : (r:ℝ)/N=1/2
  · obtain rfl := (label_half u).mp (l.trans e)
    obtain ⟨p,q⟩ := return_angle R v.start v.many (tendsto_const_nhds (x:=(0:ℝ)))
      e b c (h.mono fun _ t => t.2.2)
    refine ⟨_,p,?_⟩
    simp only [multiplier,if_pos e]
    exact q
  · have m : u≠0 := (label_half u).not.mp (l.symm ▸ e)
    refine ⟨_,ordinary_pos a m,?_⟩
    simp only [multiplier,if_neg e,one_mul]
    exact ordinary_limit v.start.zero (R.fractional v.start v.many)
      (R.matchAngle.mono fun n t => same_rigid t) b c a m

end Visit

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.angle
