import SolitonClassification.MomentTangent
import SolitonClassification.MomentMotionImage

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

open SolitonClassification.Rotating.NormalEvolution
open MeasureTheory

abbrev Position := ℝ → ℝ → ℝ

/-- Physical time, regular closed slices and the actual velocity
equation, including the right derivative at the initial time. -/
structure Flow (c : ClosedUnitFrenetCurve) (X Y : Position) : Prop where
  initialX : X 0=c.x
  initialY : Y 0=c.y
  smoothX : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => X z.1 z.2) (Ici 0 ×ˢ univ)
  smoothY : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Y z.1 z.2) (Ici 0 ×ˢ univ)
  closedX : ∀ t, 0≤t → Function.Periodic (X t) c.period
  closedY : ∀ t, 0≤t → Function.Periodic (Y t) c.period
  regular : ∀ t, 0≤t → ∀ s, 0 < curveSpeed (X t) (Y t) s
  dx : ∀ t, 0≤t → ∀ s, HasDerivWithinAt (fun r => X r s)
    (-intrinsicElasticForce (X t) (Y t) s*unitNormalX (X t) (Y t) s) (Ici 0) t
  dy : ∀ t, 0≤t → ∀ s, HasDerivWithinAt (fun r => Y r s)
    (-intrinsicElasticForce (X t) (Y t) s*unitNormalY (X t) (Y t) s) (Ici 0) t

def position (X Y : Position) (t s : ℝ) := plane (X t s) (Y t s)
def velocity (c : ClosedUnitFrenetCurve) (s : ℝ) :=
  plane (-c.force s * -c.ty s) (-c.force s*c.tx s)

variable (c : ClosedUnitFrenetCurve)

theorem unit_speed (s : ℝ) : curveSpeed c.x c.y s=1 := by
  rw [curveSpeed,c.position_unit_speed,Real.sqrt_one]

theorem intrinsic : intrinsicElasticForce c.x c.y=c.force := by
  have g : intrinsicCurvature c.x c.y=c.k := by
    rw [←c.positionCurvature_eq]
    funext s
    simp only [intrinsicCurvature,ClosedUnitFrenetCurve.positionCurvature,
      unit_speed,one_pow,div_one]
  have d : ∀ f, arcDerivative c.x c.y f=deriv f := by
    intro f
    funext s
    rw [arcDerivative,unit_speed,div_one]
  funext s
  rw [intrinsicElasticForce,d,d,g,show deriv c.k=c.v from funext fun t => (c.dk t).deriv,
    (c.dv s).deriv]
  rfl

theorem velocity_normal (s : ℝ) : det (tangent c s) (velocity c s)= -c.force s := by
  simp only [det,tangent,velocity,plane_re,plane_im]
  linear_combination -c.force s*(c.unit s)

variable {c : ClosedUnitFrenetCurve} {X Y : Position}

theorem Flow.slope (h : Flow c X Y) (s : ℝ) :
    HasDerivWithinAt (fun t => position X Y t s) (velocity c s) (Ici 0) 0 := by
  have a := h.dx 0 le_rfl s
  have b := h.dy 0 le_rfl s
  rw [h.initialX,h.initialY,intrinsic,unitNormalX,unit_speed,div_one,(c.dy s).deriv] at a
  rw [h.initialX,h.initialY,intrinsic,unitNormalY,unit_speed,div_one,(c.dx s).deriv] at b
  exact a.ofReal_comp.add (b.ofReal_comp.mul_const Complex.I)

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.unit_speed
#print axioms ClosedSimilarity.ShapeMoments.Images.intrinsic
#print axioms ClosedSimilarity.ShapeMoments.Images.velocity_normal
#print axioms ClosedSimilarity.ShapeMoments.Images.Flow.slope
