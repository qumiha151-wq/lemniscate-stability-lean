import SolitonClassification.MomentGauge
import SolitonClassification.MomentFrame

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

theorem front_dot {A B : ℝ} (h : A^2+B^2=1) (r x y p q : ℝ) :
    front A B x y / r * front A B p q + side A B x y / r * side A B p q =
    (x*p+y*q) / r := by
  simp only [front,side,div_eq_mul_inv]
  linear_combination ((x*p+y*q)*r⁻¹)*h

theorem side_dot {A B : ℝ} (h : A^2+B^2=1) (r x y p q : ℝ) :
    -(front A B x y / r) * side A B p q + side A B x y / r * front A B p q =
    (-x*q+y*p) / r := by
  simp only [front,side,div_eq_mul_inv]
  linear_combination ((-x*q+y*p)*r⁻¹)*h

theorem fit_form (c : ClosedUnitFrenetCurve) (a b u v s : ℝ) :
    -a*c.normalSupport s-b*c.tangentSupport s+u*c.ty s-v*c.tx s =
      - (-(a*c.x s-b*c.y s+u)*c.ty s+(a*c.y s+b*c.x s+v)*c.tx s) := by
  simp only [ClosedUnitFrenetCurve.normalSupport,ClosedUnitFrenetCurve.tangentSupport]
  ring

namespace Marked

variable (m : Marked) (s : ℝ) {d : ℝ} (hd : 0<d)

theorem change_ax (t : ℝ) :
    m.dil / d^4 * (m.change s hd).x t - m.rot / d^4 * (m.change s hd).y t +
      m.along s / d^3 =
      front (m.curve.tx s) (m.curve.ty s) (m.ax (old s d t)) (m.ay (old s d t)) / d^3 := by
  simp only [change,pointX,pointY,front,side,along,ax,ay]
  field_simp
  ring

theorem change_ay (t : ℝ) :
    m.dil / d^4 * (m.change s hd).y t + m.rot / d^4 * (m.change s hd).x t +
      m.across s / d^3 =
      side (m.curve.tx s) (m.curve.ty s) (m.ax (old s d t)) (m.ay (old s d t)) / d^3 := by
  simp only [change,pointX,pointY,front,side,across,ax,ay]
  field_simp
  ring

theorem change_force (t : ℝ) :
    (m.change s hd).force t = m.curve.force (old s d t)/d^3 := by
  simp only [change,ClosedUnitFrenetCurve.force]
  ring

theorem change_law : Fits (m.change s hd) (m.dil / d^4) (m.rot / d^4)
    (m.along s / d^3) (m.across s / d^3) := by
  intro t
  rw [(m.change s hd).positionForce_eq,m.change_force,m.flux,neg_div,fit_form,
    m.change_ax,m.change_ay]
  apply congrArg Neg.neg
  exact (side_dot (m.curve.unit s) (d^3) (m.ax _) (m.ay _) (m.curve.tx _) (m.curve.ty _)).symm

/-- Change scale and mark, placing the new start at the origin with
tangent along the positive horizontal axis. -/
def shift (hd : 0<d) : Marked :=
  ⟨m.change s hd,m.dil / d^4,m.rot / d^4,m.along s / d^3,m.across s / d^3,m.change_law s hd⟩

theorem shift_along (t : ℝ) :
    (m.shift s hd).along t=m.along (old s d t)/d^3 := by
  have A : (m.shift s hd).ax t =
      front (m.curve.tx s) (m.curve.ty s) (m.ax (old s d t)) (m.ay (old s d t)) / d^3 :=
    m.change_ax s hd t
  have B : (m.shift s hd).ay t =
      side (m.curve.tx s) (m.curve.ty s) (m.ax (old s d t)) (m.ay (old s d t)) / d^3 :=
    m.change_ay s hd t
  rw [along,A,B]
  exact front_dot (m.curve.unit s) (d^3) (m.ax _) (m.ay _) (m.curve.tx _) (m.curve.ty _)

theorem shift_across (t : ℝ) :
    (m.shift s hd).across t=m.across (old s d t)/d^3 := by
  rw [←neg_inj,←(m.shift s hd).flux,←neg_div,←m.flux]
  exact m.change_force s hd t

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.change_law
#print axioms ClosedSimilarity.ShapeMoments.Marked.shift_along
#print axioms ClosedSimilarity.ShapeMoments.Marked.shift_across
