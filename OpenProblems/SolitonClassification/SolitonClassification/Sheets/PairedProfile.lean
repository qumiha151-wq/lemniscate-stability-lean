import SolitonClassification.Sheets.LocalProfile

/-! # The limit displacement selects the crossing label of a pair -/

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

namespace Series

open LocalArc

def reverse (f : ℕ → Track) (n : ℕ) := (f n).reverse

theorem reflect_focus (t : ℝ) :
    Tendsto (fun p : ℕ × ℝ => (p.1,-p.2)) (focus t) (focus (-t)) :=
  tendsto_fst.prodMk (tendsto_snd.neg)

variable {f g : ℕ → Track} {z : Frame} {b t r : ℝ}

theorem Centered.backwards (h : Centered g z b) :
    Centered (reverse g) z (-b) := by
  constructor
  · intro x _
    have y := ((h.x (-x) trivial).comp (reflect_focus x)).neg
    dsimp only at y
    rw [travel_odd,mul_neg,neg_add,neg_neg] at y
    exact y
  · intro x _
    have y := ((h.y (-x) trivial).comp (reflect_focus x)).neg
    dsimp only at y
    rw [(origin_symmetry x).1,mul_neg,neg_neg] at y
    exact y

def leadGap (z : Frame) (r : ℝ) := factor z*((r-1/2)*(cycle*γ))

theorem Centered.pair (h : Centered f z 0) (k : Centered g z (leadGap z r))
    (i : 0<z.1.2) (j : t∈Ioo (-crest) crest) (e : label t=r) :
    Leading f (reverse g) t (Icc (-crest) crest)
      (fun x => factor z*travel x+0) (fun x => factor z*travel x+ -leadGap z r)
      (fun x => factor z*M x) := by
  have a := factor_pos i
  have b := k.backwards
  refine ⟨Icc_mem_nhds j.1 j.2,fun x _ => h.x x trivial,fun x _ => b.x x trivial,
    fun x _ => h.y x trivial,fun x _ => b.y x trivial,?_,?_,?_⟩
  · exact fun _ x _ y u => mul_lt_mul_of_pos_left (rise_strict x y u) a
  · rw [leadGap,←(label_eq t r).mp e]
    ring
  intro x _ y _ u
  have m := mul_lt_mul_of_pos_left (travel_strict u) a
  exact add_lt_add (add_lt_add_left m 0) (add_lt_add_left m _)

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Centered.backwards
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Centered.pair
