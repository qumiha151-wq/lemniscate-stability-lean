import SolitonClassification.Transverse.QuietCoordinates

/-! # Uniqueness on a quiet section up to translation of frozen time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open GlobalSupport FrozenStress

def frozenPoint (z : Orbit) (x : ℝ) : Phase := ![z.k x,z.v x,z.p x,z.q x]

theorem frozen_d (z : Orbit) (s x : ℝ) :
    HasDerivAt (fun t => frozenPoint z (s+t)) (rhs 0 (frozenPoint z (s+x))) x := by
  have d := (hasDerivAt_id' x).const_add s
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j <;> simp [frozenPoint,rhs]
  · simpa [Function.comp_def] using (z.dk _).comp x d
  · simpa [Function.comp_def] using (z.dv _).comp x d
  · simpa [Function.comp_def] using (z.dp _).comp x d
  · simpa [Function.comp_def] using (z.dq _).comp x d

theorem frozen_shift (z : Orbit) (s x : ℝ) :
    frozenPoint z (s+x) = solution 0 (frozenPoint z s) x :=
  by
    have e : (fun t => frozenPoint z (s+t)) = solution 0 (frozenPoint z s) :=
      (exists_unique_solution 0 (frozenPoint z s)).unique
        ⟨by simp,frozen_d z s⟩ ⟨solution_zero _ _,solution_derivative _ _⟩
    exact congrFun e x

theorem same_past {z y : Orbit} {s t : ℝ} (i : ∀ x ≤ s, Quiet z x)
    (j : ∀ x ≤ t, Quiet y x) (g : total z s=total y t) :
    frozenPoint z s = frozenPoint y t := by
  let u : Orbit :=
    { k x := y.k (t-s+x)
      v x := y.v (t-s+x)
      p x := y.p (t-s+x)
      q x := y.q (t-s+x)
      dk x := by simpa [Function.comp_def] using (y.dk _).comp x ((hasDerivAt_id' x).const_add (t-s))
      dv x := by simpa [Function.comp_def] using (y.dv _).comp x ((hasDerivAt_id' x).const_add (t-s))
      dp x := by simpa [Function.comp_def] using (y.dp _).comp x ((hasDerivAt_id' x).const_add (t-s))
      dq x := by simpa [Function.comp_def] using (y.dq _).comp x ((hasDerivAt_id' x).const_add (t-s))
      unit x := y.unit _ }
  have k : ∀ x ≤ s, Quiet u x := fun x l => j _ (by linarith : t-s+x ≤ t)
  have d : total u s = total y t := by simp [total,u,Orbit.f]
  obtain ⟨a,b,c,e⟩ := Quiet.same i k le_rfl (g.trans d.symm)
  simp only [u,sub_add_cancel] at a b c e
  rw [frozenPoint,frozenPoint,a,b,c,e]

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.same_past
#print axioms ClosedSimilarity.Limits.Ray.frozen_shift
