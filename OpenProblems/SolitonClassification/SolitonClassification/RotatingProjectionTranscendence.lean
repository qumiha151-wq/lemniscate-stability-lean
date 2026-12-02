import SolitonClassification.AlgebraicPositionShapes
import SolitonClassification.TranscendentalRotatingCurve

noncomputable section
namespace SolitonClassification.Rotating.IntegerTarget.Physical
open ClosedSimilarity ClosedSimilarity.AlgebraicContinuation

/-- Every nonzero real direction on the same physical two-crossing immersion
simultaneously has transcendental projected position and projected velocity
as functions of arclength. -/
theorem all_projections_transcendental {P : Seed} (ev : PrimitiveEvolution P)
    (u v : ℝ) (dir : 0 < u^2+v^2) :
    (¬ AlgebraicTrace (fun s => u*P.I.x s+v*P.I.y s)) ∧
    (¬ AlgebraicTrace (fun s => u*deriv P.I.x s+v*deriv P.I.y s)) := by
  obtain ⟨c,cx,cy,ck,_,law⟩:=P.exists_frenet_data
  have dx : deriv P.I.x = c.tx := funext fun s => cx ▸ (c.dx s).deriv
  have dy : deriv P.I.y = c.ty := funext fun s => cy ▸ (c.dy s).deriv
  have no : ¬ AlgebraicTrace (fun s => u*c.tx s+v*c.ty s) := by
    intro alg
    exact genuinely_rotating_curvature_transcendental ev
      (ck ▸ c.curvature_algebraic_of_velocity_projection 1 P.b 0 0 u v law dir alg)
  rw [dx,dy,←cx,←cy]
  exact ⟨fun h => no (c.algebraic_projection_velocity_of_position 1 P.b 0 0 u v law h),no⟩

theorem exists_two_crossing_all_projections_transcendental :
    ∃ P : Seed, DoublePointEvolution P ∧ ∀u v : ℝ, 0 < u^2+v^2 →
      (¬ AlgebraicTrace (fun s => u*P.I.x s+v*P.I.y s)) ∧
      (¬ AlgebraicTrace (fun s => u*deriv P.I.x s+v*deriv P.I.y s)) := by
  obtain ⟨P,ev⟩:=exists_primitive_two_double_point_evolution
  exact ⟨P,ev,all_projections_transcendental ev.evolution⟩

end SolitonClassification.Rotating.IntegerTarget.Physical
#print axioms SolitonClassification.Rotating.IntegerTarget.Physical.exists_two_crossing_all_projections_transcendental
