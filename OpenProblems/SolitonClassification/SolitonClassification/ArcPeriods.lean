import SolitonClassification.ArcPictures

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {m : Marked} {c : ClosedUnitFrenetCurve} {L : ℝ} {p : Signature}

theorem derivative_period {f : ℝ → ℝ} (h : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro s
  rw [←deriv_comp_add_const]
  exact congrArg (fun u => deriv u s) (funext h)

theorem state_period (h : Function.Periodic (pos m.curve) L) :
    Function.Periodic m.physical L := by
  have x : Function.Periodic m.curve.x L := fun t => by
    simpa only [pos,plane_re] using congrArg Complex.re (h t)
  have y : Function.Periodic m.curve.y L := fun t => by
    simpa only [pos,plane_im] using congrArg Complex.im (h t)
  have u : Function.Periodic m.curve.tx L := fun t => by
    simpa only [(m.curve.dx _).deriv] using derivative_period x t
  have v : Function.Periodic m.curve.ty L := fun t => by
    simpa only [(m.curve.dy _).deriv] using derivative_period y t
  have k : Function.Periodic m.curve.k L := by
    rw [←m.curve.positionCurvature_eq]
    intro s
    simp only [ClosedUnitFrenetCurve.positionCurvature,derivative_period x s,derivative_period y s,
      derivative_period (derivative_period x) s,derivative_period (derivative_period y) s]
  have a : Function.Periodic m.curve.v L := fun t => by
    simpa only [(m.curve.dk _).deriv] using derivative_period k t
  intro t
  funext j
  cases j <;> simp only [Marked.physical,x t,y t,u t,v t,k t,a t]

theorem same_periods (d : Canonical p) (t : ℝ) :
    Function.Periodic (point (cut p)) t ↔ Function.Periodic (route p) t := by
  obtain ⟨m,g,rfl⟩ := ((classification _).mp d).exists
  rw [point_anchor g.toAnchored,from_anchor g.toAnchored]
  refine ⟨state_period,fun h s => ?_⟩
  exact congrArg (fun z => plane (z .x) (z .y)) (h s)

theorem primitive_position {q : Quad} (d : Primitive q L) (t : ℝ) (ht : 0<t) :
    Function.Periodic (point q) t ↔ ∃! n : ℕ, 0<n ∧ t=n*L := by
  have f := same_periods d.1 t
  rw [cut_attach] at f
  rw [f,←unique_cover d,domain_iff d.1,durations,mem_ofPred_eq,and_iff_right ht]

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.derivative_period
#print axioms ClosedSimilarity.ShapeMoments.Shooting.state_period
#print axioms ClosedSimilarity.ShapeMoments.Shooting.same_periods
#print axioms ClosedSimilarity.ShapeMoments.Shooting.primitive_position
