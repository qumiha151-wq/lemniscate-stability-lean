import SolitonClassification.Transverse.InnerLaunch
import SolitonClassification.IncomingSign

/-! # Realization of every cluster state as a full-line frozen orbit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open GlobalSupport FrozenStress

namespace LaunchData

variable {q : ℝ} {a : Phase} (d : LaunchData q a)

theorem coord (u : Phase) (x : ℝ) (j : Fin 4) :
    HasDerivAt (fun t => solution 0 u t j) (rhs 0 (solution 0 u x) j) x :=
  hasDerivAt_pi.mp (solution_derivative _ _ _) j

include d in
theorem constant_norm (s : ℝ) : solution 0 a s 2^2+solution 0 a s 3^2 = 1 := by
  let f (x : ℝ) := solution 0 a x 2^2+solution 0 a x 3^2
  have e (x) : HasDerivAt f 0 x := by
    apply (((coord a x 2).pow 2).add ((coord a x 3).pow 2)).congr_deriv
    simp [rhs];ring
  have h := is_const_of_deriv_eq_zero (f:=f) (fun x => (e x).differentiableAt)
    (fun x => (e x).deriv) s 0
  exact h.trans (by unfold f;rw [solution_zero];exact d.unit)

def orbit : Orbit where
  k x := solution 0 a x 0
  v x := solution 0 a x 1
  p x := solution 0 a x 2
  q x := solution 0 a x 3
  dk x := coord _ x 0
  dv x := coord _ x 1
  dp x := coord _ x 2
  dq x := by simpa [rhs] using coord a x 3
  unit := d.constant_norm

theorem initial : d.orbit.k 0 + d.orbit.v 0 + d.orbit.f 0 = q := by
  simpa [orbit,Orbit.f,solution_zero,sub_eq_add_neg] using d.section_eq

theorem small {t : ℝ} (i : t ≤ 0) :
    |d.orbit.k t| ≤ 1/1000 ∧ |d.orbit.v t| ≤ 1/1000 ∧ |d.orbit.f t| ≤ 1/1000 ∧
    1/2 ≤ d.orbit.g t :=
  ⟨(d.past t i).k,(d.past t i).v,by rw [Orbit.f,abs_neg];exact (d.past t i).f,
    (d.past t i).g.1⟩

end LaunchData

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.LaunchData.constant_norm
#print axioms ClosedSimilarity.Limits.Ray.LaunchData.small
