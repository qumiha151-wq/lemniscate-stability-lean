import LengthGrowth.ActualFlow.RotatingTaylor

noncomputable section
namespace LengthGrowth.RotatingFront.Matching

/-- All the inequalities for a nominal slab are polynomial bounds on [0,1]
when its five functions are polynomial. No perturbed solution is an input. -/
structure Nominal where
  q : ℝ → State
  V : ℝ → State →L[ℝ] State
  p : ℝ → State
  W : ℝ → State →L[ℝ] State
  A : ℝ → State →L[ℝ] State
  dq : ∀ t, HasDerivAt q (p t) t
  dV : ∀ u t, HasDerivAt (fun r => V r u) (W t u) t
  cp : Continuous p
  cW : ∀ u, Continuous (fun t => W t u)
  start : ∀ u, V 0 u = u
  size : ∀ t ∈ I, ‖V t‖ ≤ 20
  box : ∀ t ∈ I, Box (q t)
  matrix : ∀ t ∈ I, ∀ u, A t u = jac (q t) u
  state : ∀ t ∈ I, ‖field (q t)-p t‖ ≤ 1/10^28
  variation : ∀ t ∈ I, ‖(A t).comp (V t) - W t‖ ≤ 1/10^12

def Nominal.toStep (s : Nominal) : Step field where
  q := s.q
  p := s.p
  V := s.V
  W := s.W
  A := s.A
  dq := s.dq
  dV := s.dV
  cp := s.cp
  cW := s.cW
  start := s.start
  size := s.size
  drift := by
    intro t ht
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro u
    rw [s.matrix t ht]
    exact jac_bound (s.box t ht) u
  state := s.state
  variation := s.variation
  nonlinear := by
    intro t ht a b ha hb
    rw [s.matrix t ht]
    exact jac_remainder (s.box t ht) a b ha hb

end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.Nominal.toStep
