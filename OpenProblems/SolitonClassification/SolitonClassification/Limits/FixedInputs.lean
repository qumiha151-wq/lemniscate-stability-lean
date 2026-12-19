import SolitonClassification.Limits.MovingSpread

/-! # The generator parameters remain constant under a shift of phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

section Components
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] {f : ℝ → E × F} {x : ℝ} {v : E × F}

theorem left_d (h : HasDerivAt f v x) : HasDerivAt (fun t => (f t).1) v.1 x :=
  HasFDerivAt.comp_hasDerivAt (l:=Prod.fst) (l':=ContinuousLinearMap.fst ℝ E F) x hasFDerivAt_fst h

theorem right_d (h : HasDerivAt f v x) : HasDerivAt (fun t => (f t).2) v.2 x :=
  HasFDerivAt.comp_hasDerivAt (l:=Prod.snd) (l':=ContinuousLinearMap.snd ℝ E F) x hasFDerivAt_snd h

end Components

def params (z : State) := z.2.2.2

theorem Trajectory.params_eq {r : ℝ} {f : ℝ → State} (a : Trajectory r f) (x y : ℝ) :
    params (f x)=params (f y) := by
  have d (t : ℝ) : HasDerivAt (fun t => params (f t)) 0 t := by
    apply (right_d (right_d (right_d (a.derivative t)))).congr_deriv
    simp [waveField,field,raw,triple]
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) x y

theorem Trajectory.fixed_gap {r : ℝ} {f : ℝ → State} (a : Trajectory r f) (x c : ℝ) :
    params (c • (advance r f x-f x))=0 := by
  change c • (params (f _)-params (f x))=0
  rw [a.params_eq _ x,sub_self,smul_zero]

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Trajectory.fixed_gap
