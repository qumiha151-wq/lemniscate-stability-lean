import SolitonClassification.Ray.PhaseFloor

/-! # Continuity of the real phase for jointly continuous input data -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def phaseRead (h d : ℝ) (k w f : ℝ → ℝ) (t : ℝ) :=
  ovalStart (k 0/rootAt d (w 0)) + ∫ u in (0:ℝ)..t, tick h d (k u) (w u) (f u)

theorem phaseRead_c {X : Type*} [TopologicalSpace X] {h d t : X → ℝ}
    {k w f : X → ℝ → ℝ} (a : Continuous h) (b : Continuous d) (p : ∀ x, 0 < d x)
    (u : Continuous (Function.uncurry k)) (v : Continuous (Function.uncurry w))
    (l : Continuous (Function.uncurry f)) (j : Continuous t) :
    Continuous (fun x => phaseRead (h x) (d x) (k x) (w x) (f x) (t x)) := by
  have g : Continuous (fun x : X => (x,(0:ℝ))) := continuous_id.prodMk continuous_const
  have q : Continuous (fun x => ovalStart (k x 0/rootAt (d x) (w x 0))) :=
    start_cont.comp ((u.comp g).div (root_c b (v.comp g))
      (fun x => (root_pos (p x) _).ne'))
  exact q.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x s => tick (h x) (d x) (k x s) (w x s) (f x s))
    (tick_c (a.comp continuous_fst) (b.comp continuous_fst) u v l (fun x => p x.1)) j)

theorem Run.phase_eq {L q c : ℝ} (z : Run L q c) (t : ℝ) :
    z.phase t = phaseRead z.motion.h z.floor z.motion.K z.motion.w z.motion.F t := rfl

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.phaseRead_c
#print axioms ClosedSimilarity.Limits.Ray.Run.phase_eq
