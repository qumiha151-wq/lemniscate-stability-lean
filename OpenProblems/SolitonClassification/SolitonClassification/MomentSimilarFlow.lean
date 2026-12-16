import SolitonClassification.MomentGlobal

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

open SolitonClassification.Rotating.NormalEvolution
open MeasureTheory

def factor (a b t : ℝ) :=
  plane (dilationScale (a*t)*Real.cos (b/a*logClock (a*t)))
    (dilationScale (a*t)*Real.sin (b/a*logClock (a*t)))

/-- Both the image equality and the correspondence of parameter
circles are retained, including the number of traversals. -/
def Expands (c : ClosedUnitFrenetCurve) (X Y : Position) :=
  ∃ (a b : ℝ) (o : ℂ), 0<a ∧ ∀ t, 0≤t → ∃ φ : ℝ → ℝ,
    Function.Bijective φ ∧ (∀ s, φ (s+c.period)=φ s+c.period) ∧ (∀ s, 0<deriv φ s) ∧
      ∀ s, position X Y t s = o + factor a b t*(pos c (φ s)-o)

theorem factor_size (a b t : ℝ) :
    (factor a b t).re^2+(factor a b t).im^2=dilationScale (a*t)^2 := by
  rw [factor,plane_re,plane_im]
  linear_combination dilationScale (a*t)^2 * (Real.sin_sq_add_cos_sq (b/a*logClock (a*t)))

namespace Placement
variable {m : Marked} (l : Placement m)

def center := plane (-l.u) (-l.v)
def clock (t : ℝ) := logClock (l.d^4*t)

theorem motion_x (t s : ℝ) :
    l.flowX t s = Real.exp (l.clock t)*
      (Real.cos (m.rot/l.d^4*l.clock t)*(m.curve.x (l.label t s)+l.u)
       -Real.sin (m.rot/l.d^4*l.clock t)*(m.curve.y (l.label t s)+l.v))-l.u := by
  let r := Motion.normalParameter l.seed (l.clock t) (l.d*s)
  change Real.exp (l.clock t)*(Real.cos (m.rot/l.d^4*l.clock t)*l.x0 r-
    Real.sin (m.rot/l.d^4*l.clock t)*l.y0 r)/l.d-l.u=_
  rw [x0,y0]
  change _ = Real.exp (l.clock t)*(Real.cos (m.rot/l.d^4*l.clock t)*
    (m.curve.x (r/l.d)+l.u)-Real.sin (m.rot/l.d^4*l.clock t)*(m.curve.y (r/l.d)+l.v))-l.u
  field_simp [l.pos.ne']

theorem motion_y (t s : ℝ) :
    l.flowY t s = Real.exp (l.clock t)*
      (Real.sin (m.rot/l.d^4*l.clock t)*(m.curve.x (l.label t s)+l.u)
       +Real.cos (m.rot/l.d^4*l.clock t)*(m.curve.y (l.label t s)+l.v))-l.v := by
  let r := Motion.normalParameter l.seed (l.clock t) (l.d*s)
  change Real.exp (l.clock t)*(Real.sin (m.rot/l.d^4*l.clock t)*l.x0 r+
    Real.cos (m.rot/l.d^4*l.clock t)*l.y0 r)/l.d-l.v=_
  rw [x0,y0]
  change _ = Real.exp (l.clock t)*(Real.sin (m.rot/l.d^4*l.clock t)*
    (m.curve.x (r/l.d)+l.u)+Real.cos (m.rot/l.d^4*l.clock t)*(m.curve.y (r/l.d)+l.v))-l.v
  field_simp [l.pos.ne']

theorem formula (t s : ℝ) : position l.flowX l.flowY t s =
    l.center+factor m.dil m.rot t*(Images.pos m.curve (l.label t s)-l.center) := by
  rw [position,l.motion_x,l.motion_y,←l.scale]
  apply Complex.ext <;>
    simp only [center,Images.pos,clock,factor,dilationScale,plane_re,plane_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring

theorem expands : Expands m.curve l.flowX l.flowY :=
  ⟨m.dil,m.rot,l.center,m.positive,fun t _ => ⟨l.label t,l.label_bijective t,
    l.label_shift t,l.label_deriv t,l.formula t⟩⟩

end Placement

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.factor_size
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.formula
#print axioms ClosedSimilarity.ShapeMoments.Images.Placement.expands
