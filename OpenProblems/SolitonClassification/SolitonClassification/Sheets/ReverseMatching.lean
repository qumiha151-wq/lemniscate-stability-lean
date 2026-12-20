import SolitonClassification.Sheets.ReturnPair

/-! # The oriented real graph equation is exactly the complex coincidence condition -/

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

open LocalArc

theorem graph_eq {F G : ℝ → ℂ} {v : ℝ} (i : Sign v) (x y : ℝ) :
    Hit (planeTrack (-v) F) (planeTrack v G).reverse x y ↔ F x=G (-y) := by
  simp only [Hit,planeTrack,Track.reverse,neg_neg,neg_mul,←sub_eq_add_neg,
    sub_eq_zero,mul_right_inj' i.ne]
  exact Complex.ext_iff.symm

theorem graph_det {F G : ℝ → ℂ} {x y : ℝ} {W U : ℂ}
    (u : HasDerivAt F W x) (w : HasDerivAt G U (-y)) (v : ℝ) :
    determinant (planeTrack (-v) F) (planeTrack v G).reverse x y x y= -v*wedge W U := by
  have a : HasDerivAt (planeTrack (-v) F).X W.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x u
  have b : HasDerivAt (planeTrack (-v) F).Y (- -v*W.im) x :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x u).const_mul _
  have c : HasDerivAt (planeTrack v G).reverse.X U.re y :=
    Track.reverse_d (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (-y) w)
  have d : HasDerivAt (planeTrack v G).reverse.Y (-v*U.im) y :=
    Track.reverse_d ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (-y) w).const_mul _)
  rw [determinant,rate_self,rate_self,rate_self,rate_self,a.deriv,b.deriv,c.deriv,d.deriv,wedge_eq]
  ring

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.graph_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.graph_det
