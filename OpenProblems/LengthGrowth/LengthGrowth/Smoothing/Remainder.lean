import LengthGrowth.Smoothing.FormBounds

/-! # The curvature equation and its lower-order terms -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


def cube : Scalar := (1/2:ℝ) • (fieldK 0*fieldK 0*fieldK 0)
def elastic : Scalar := fieldK 2+cube
def metric : Scalar := fieldK 0*elastic

/-- The time derivative of the i-th curvature derivative is minus
the (i+4)-th derivative plus this remainder. -/
def R : ℕ → Scalar
  | 0 => (-1:ℝ) • (D (D cube)+fieldK 0*metric)
  | i+1 => D (R i)-metric*fieldK (i+1)

theorem cube_form : Form 3 3 0 cube :=
  (((Form.base 0).prod (Form.base 0)).prod (Form.base 0)).times _

theorem elastic_form : Form 3 5 2 elastic :=
  (Form.base 2).plus (cube_form.relax (by decide) (by decide))

theorem metric_form : Form 4 6 2 metric :=
  ((Form.base 0).relax le_rfl (by decide : 0≤2)).prod elastic_form

theorem remainder_form (i : ℕ) : Form (i+5) (2*i+7) (i+2) (R i) := by
  induction i with
  | zero =>
    exact (cube_form.differentiate.differentiate.plus
      (((Form.base 0).relax le_rfl (by decide : 0≤2)).prod metric_form)).times _
  | succ i ih =>
    rw [R,show 2*(i+1)+7=2*i+7+2 by omega]
    apply ih.differentiate.minus
    have a : Form 4 6 (i+2+1) metric := metric_form.relax le_rfl (by omega)
    have b := a.prod ((Form.base (i+1)).relax le_rfl (by omega))
    rw [show 4+(i+1+1)=i+1+5 by omega] at b
    exact b.relax (by omega) le_rfl

variable (g : PeriodicRegularPosition)

theorem elastic_eq : elastic g=force g.position := by
  funext u
  change curvatureSecond g.position u+
    1/2*(curvature g.position u*curvature g.position u*curvature g.position u)=_
  rw [force];ring

theorem metric_eq (u : ℝ) :
    metric g u=curvature g.position u*force g.position u := by
  change _ * elastic g u=_
  rw [elastic_eq];rfl

theorem D_field (i : ℕ) : D (fieldK i)=fieldK (i+1) := rfl

theorem D_plus {d w r m i j : ℕ} {f h : Scalar} (a : Form d w r f) (b : Form m i j h) :
    D (f+h)=D f+D h := by
  funext g x
  change (speed g.position x)⁻¹*deriv (f g+h g) x=
    (speed g.position x)⁻¹*deriv (f g) x+(speed g.position x)⁻¹*deriv (h g) x
  rw [((a.der g x).add (b.der g x)).deriv,mul_add]

theorem D_minus {d w r m i j : ℕ} {f h : Scalar} (a : Form d w r f) (b : Form m i j h) :
    D (f-h)=D f-D h := by
  funext g x
  change (speed g.position x)⁻¹*deriv (f g-h g) x=
    (speed g.position x)⁻¹*deriv (f g) x-(speed g.position x)⁻¹*deriv (h g) x
  rw [((a.der g x).sub (b.der g x)).deriv,mul_sub]

theorem rate_base (u : ℝ) :
    bendingRate g.position u=R 0 g u-fieldK 4 g u := by
  have a : D (D elastic)=fieldK 4+D (D cube) := by
    rw [elastic,D_plus (Form.base 2) cube_form,D_field,
      D_plus (Form.base 3) cube_form.differentiate,D_field]
  have b : arcDerivative g.position (arcDerivative g.position (force g.position)) u=
      fieldK 4 g u+D (D cube) g u := by
    rw [←elastic_eq];exact congrFun (congrFun a g) u
  rw [bendingRate,b,R]
  change _=(-1)*(D (D cube) g u+curvature g.position u*metric g u)-fieldK 4 g u
  rw [metric_eq]
  ring

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.remainder_form
#print axioms LengthGrowth.Smoothing.rate_base
