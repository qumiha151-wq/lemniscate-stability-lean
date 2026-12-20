import SolitonClassification.Ray.SupportMargin
import SolitonClassification.SupportFlowContinuity

/-! # A global two-parameter family of support trajectories -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open GlobalSupport

def seed (c d : ℝ) : Phase := ![c,0,-d,0]

def flight (c d : ℝ) := solution 1 (seed c d)

theorem flight0 (c d : ℝ) : flight c d 0 = seed c d := solution_zero _ _

theorem flightD (c d s : ℝ) (i : Fin 4) :
    HasDerivAt (fun t => flight c d t i) (rhs 1 (flight c d s) i) s :=
  hasDerivAt_pi.mp (solution_derivative 1 (seed c d) s) i

theorem flightC {X : Type*} [TopologicalSpace X] {c d s : X → ℝ}
    (a : Continuous c) (b : Continuous d) (e : Continuous s) :
    Continuous (fun x => flight (c x) (d x) (s x)) := by
  have k : Continuous (fun x => seed (c x) (d x)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [seed] <;> fun_prop
  exact continuous_solution.comp (e.prodMk (continuous_const.prodMk k))

def family (c d : ℝ) : Shot where
  k s := flight c d s 0
  v s := flight c d s 1
  F s := -flight c d s 2
  G s := flight c d s 3
  θ s := ∫ t in (0:ℝ)..s, flight c d t 0
  dk s := flightD c d s 0
  dv s := by
    convert flightD c d s 1 using 1
    simp [rhs]
    ring
  dF s := by
    convert (flightD c d s 2).neg using 1 <;> try rfl
    simp [rhs]
  dG s := by
    convert flightD c d s 3 using 1
    simp [rhs]
  turn s := by
    have k : Continuous (fun r => flight c d r 0) :=
      continuous_iff_continuousAt.mpr (fun t => (flightD c d t 0).continuousAt)
    exact intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable _ _)
      (k.stronglyMeasurableAtFilter _ _) k.continuousAt
  v0 := by simp [flight0,seed]
  G0 := by simp [flight0,seed]
  θ0 := by simp

@[simp] theorem initial_k (c d : ℝ) : (family c d).k 0 = c := by simp [family,flight0,seed]

@[simp] theorem initial_F (c d : ℝ) : (family c d).F 0 = d := by simp [family,flight0,seed]

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.family
#print axioms ClosedSimilarity.Limits.Ray.initial_F
