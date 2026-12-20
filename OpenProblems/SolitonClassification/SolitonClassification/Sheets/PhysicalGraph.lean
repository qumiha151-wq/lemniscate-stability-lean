import SolitonClassification.Sheets.ReverseMatching

/-! # Transport the local graph determinant back to the original tangent vectors -/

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
variable {p : Profile} (g : p.slow.Chart)

def arcTime (p : Profile) (d x : ℝ) := windowTime p x+d

def arcPoint (d x : ℝ) := p.X (arclength g (arcTime p d x))

theorem zoom_eq {a b : ℝ} (r : rigid p a=rigid p b) (d e β : ℝ) (o : ℂ) (x y : ℝ) :
    zoom g a d β o x=zoom g b e β o y ↔ arcPoint g d x=arcPoint g e y := by
  rw [zoom,zoom,smul_right_inj p.Hp.ne',mul_right_inj' (align_ne p β),sub_left_inj]
  unfold drawn
  rw [frame_read,frame_read,r,mul_right_inj' (rigid_ne p b)]
  exact div_left_inj' (show (p.A:ℂ)≠0 by exact_mod_cast p.Ap.ne')

theorem zoom_tangent (a d β : ℝ) (o : ℂ) (x : ℝ) :
    HasDerivAt (zoom g a d β o)
      (weight g (arcTime p d x) •
        (align p β*rigid p a*p.T (arclength g (arcTime p d x)))) x := by
  rw [mul_assoc (align p β),tangent_read]
  exact magnified_d ..

theorem physical_det {a b : ℝ} (r : rigid p a=rigid p b) (d e β : ℝ) (o : ℂ) (x y v : ℝ)
    (h : 0<determinant (planeTrack (-v) (zoom g a d β o))
      (planeTrack v (zoom g b e β o)).reverse x y x y) :
    Transverse p (arclength g (arcTime p d x)) (arclength g (arcTime p e (-y))) := by
  rw [graph_det (zoom_tangent g a d β o x) (zoom_tangent g b e β o (-y)),r,wedge_transport] at h
  intro k
  rw [k,mul_zero,mul_zero] at h
  exact (lt_irrefl _ h)

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.zoom_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.physical_det
