import SolitonClassification.MomentAtlas

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Parameter of the old curve after choosing the mark s and rescaling by d. -/
def old (s d t : ℝ) := s+t/d

theorem old_rate (s d t : ℝ) {f : ℝ → ℝ} {r : ℝ}
    (h : HasDerivAt f r (old s d t)) :
    HasDerivAt (fun u => f (old s d u)) (r/d) t := by
  have a : HasDerivAt (old s d) (1/d) t :=
    ((hasDerivAt_id' t).div_const d).const_add s
  apply (h.comp t a).congr_deriv
  ring

theorem old_period {f : ℝ → ℝ} {L d : ℝ} (p : Function.Periodic f L)
    (s : ℝ) (hd : 0<d) : Function.Periodic (fun t => f (old s d t)) (d*L) := by
  intro t
  simp only [old,add_div,mul_div_cancel_left₀ _ hd.ne',←add_assoc,p _]

/-- The coordinates of a vector in the initial tangent and normal directions. -/
def front (A B x y : ℝ) := A*x+B*y
def side (A B x y : ℝ) := -B*x+A*y

theorem rotated_unit {A B x y : ℝ} (h : A^2+B^2=1) (e : x^2+y^2=1) :
    front A B x y ^2 + side A B x y ^2 = 1 := by
  unfold front side
  linear_combination (x^2+y^2)*h+e

theorem front_rate {f g : ℝ → ℝ} {x y t : ℝ}
    (a : HasDerivAt f x t) (b : HasDerivAt g y t) (A B : ℝ) :
    HasDerivAt (fun u => front A B (f u) (g u)) (front A B x y) t :=
  (a.const_mul A).add (b.const_mul B)

theorem side_rate {f g : ℝ → ℝ} {x y t : ℝ}
    (a : HasDerivAt f x t) (b : HasDerivAt g y t) (A B : ℝ) :
    HasDerivAt (fun u => side A B (f u) (g u)) (side A B x y) t :=
  (a.const_mul (-B)).add (b.const_mul A)

namespace Marked
variable (m : Marked) (s : ℝ) {d : ℝ}

def pointX (d t : ℝ) :=
  d * front (m.curve.tx s) (m.curve.ty s)
    (m.curve.x (old s d t) - m.curve.x s) (m.curve.y (old s d t) - m.curve.y s)
def pointY (d t : ℝ) :=
  d * side (m.curve.tx s) (m.curve.ty s)
    (m.curve.x (old s d t) - m.curve.x s) (m.curve.y (old s d t) - m.curve.y s)
def rayX (d t : ℝ) :=
  front (m.curve.tx s) (m.curve.ty s) (m.curve.tx (old s d t)) (m.curve.ty (old s d t))
def rayY (d t : ℝ) :=
  side (m.curve.tx s) (m.curve.ty s) (m.curve.tx (old s d t)) (m.curve.ty (old s d t))

def change (hd : 0<d) : ClosedUnitFrenetCurve where
  period := d*m.curve.period
  period_pos := mul_pos hd m.curve.period_pos
  x := m.pointX s d
  y := m.pointY s d
  tx := m.rayX s d
  ty := m.rayY s d
  k t := m.curve.k (old s d t)/d
  v t := m.curve.v (old s d t)/d^2
  w t := m.curve.w (old s d t)/d^3
  dx := by
    intro t
    apply ((front_rate ((old_rate s d t (m.curve.dx _)).sub_const (m.curve.x s))
      ((old_rate s d t (m.curve.dy _)).sub_const (m.curve.y s)) (m.curve.tx s) (m.curve.ty s)).const_mul d).congr_deriv
    simp only [rayX,front]
    field_simp
  dy := by
    intro t
    apply ((side_rate ((old_rate s d t (m.curve.dx _)).sub_const (m.curve.x s))
      ((old_rate s d t (m.curve.dy _)).sub_const (m.curve.y s)) (m.curve.tx s) (m.curve.ty s)).const_mul d).congr_deriv
    simp only [rayY,side]
    field_simp
  dtx := by
    intro t
    apply (front_rate (old_rate s d t (m.curve.dtx _)) (old_rate s d t (m.curve.dty _)) (m.curve.tx s) (m.curve.ty s)).congr_deriv
    simp only [front,rayY,side]
    ring
  dty := by
    intro t
    apply (side_rate (old_rate s d t (m.curve.dtx _)) (old_rate s d t (m.curve.dty _)) (m.curve.tx s) (m.curve.ty s)).congr_deriv
    simp only [side,rayX,front]
    ring
  dk := by
    intro t
    apply ((old_rate s d t (m.curve.dk _)).div_const d).congr_deriv
    ring
  dv := by
    intro t
    apply ((old_rate s d t (m.curve.dv _)).div_const (d^2)).congr_deriv
    ring
  continuous_w := (m.curve.continuous_w.comp (show Continuous (old s d) by unfold old; fun_prop)).div_const _
  unit t := rotated_unit (m.curve.unit s) (m.curve.unit (old s d t))
  periodic_x t := by
    simp only [pointX,old_period m.curve.periodic_x s hd t,old_period m.curve.periodic_y s hd t]
  periodic_y t := by
    simp only [pointY,old_period m.curve.periodic_x s hd t,old_period m.curve.periodic_y s hd t]
  periodic_tx t := by
    simp only [rayX,old_period m.curve.periodic_tx s hd t,old_period m.curve.periodic_ty s hd t]
  periodic_ty t := by
    simp only [rayY,old_period m.curve.periodic_tx s hd t,old_period m.curve.periodic_ty s hd t]
  periodic_k t := by
    simp only [old_period m.curve.periodic_k s hd t]
  periodic_v t := by
    simp only [old_period m.curve.periodic_v s hd t]

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.old_period
#print axioms ClosedSimilarity.ShapeMoments.Marked.change
