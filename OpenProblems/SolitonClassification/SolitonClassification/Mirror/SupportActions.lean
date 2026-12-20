import SolitonClassification.Mirror.SupportFlow

/-! # Translations, parameter reversals and changes of curvature sign in the support system -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

open ShapeMoments.Shooting

def sceneData (p : Profile) (s r η t : ℝ) : QuadState :=
  let x := s+r*t
  ((η*p.c.k x,η*r*p.c.v x),(r*p.c.tangentSupport x,η*p.c.normalSupport x))

theorem scene_data (p : Profile) (s : ℝ) {r η : ℝ} (u : Sign r) (v : Sign η) :
    Trajectory p.a (η*r*p.b) (sceneData p s r η) := by
  intro t
  have d := label_rate s r t
  have y := ((((p.c.dk _).comp t d).const_mul η).prodMk
    (((p.c.dv _).comp t d).const_mul (η*r))).prodMk
    ((((p.c.tangentSupport_hasDerivAt _).comp t d).const_mul r).prodMk
    (((p.c.normalSupport_hasDerivAt _).comp t d).const_mul η))
  apply y.congr_deriv
  have l := load_eq p (s+r*t)
  rw [ClosedUnitFrenetCurve.force] at l
  simp only [dynamics,sceneData,label,Prod.mk.injEq]
  refine ⟨⟨by ring,?_⟩,⟨?_,by ring⟩⟩
  · linear_combination η*l+η*p.c.k (s+r*t)^3/2*v.sq+
      η*(p.c.w (s+r*t)+p.b*p.c.tangentSupport (s+r*t))*u.sq
  linear_combination (1+p.c.k (s+r*t)*p.c.normalSupport (s+r*t))*u.sq-
    p.c.k (s+r*t)*p.c.normalSupport (s+r*t)*v.sq

theorem scene_base (p : Profile) (s : ℝ) :
    Trajectory p.a p.b (sceneData p s 1 1) := by
  simpa only [one_mul] using scene_data p s (.inl rfl) (.inl rfl)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.scene_data
