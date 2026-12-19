import SolitonClassification.Limits.PhaseState

/-! # Actual solutions in phase time and the induced period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def phase (r x : ℝ) := r*x+crest
def eps (r : ℝ) := 1/(2*r)
def waveField (r x : ℝ) := field (eps r) (M (phase r x)) (V (phase r x))

structure Trajectory (r : ℝ) (f : ℝ → State) : Prop where
  positive : 0<r
  live : ∀ x, 0<W (f x)
  forward : ∀ x, 0<speed (eps r) (M (phase r x)) (V (phase r x)) (f x)
  derivative : ∀ x, HasDerivAt f (waveField r x (f x)) x

variable (p : Profile) (a : p.slow.Chart)
def path := state p ∘ a.time

theorem actual : Trajectory p.slow.rate (path p a) := by
  refine ⟨p.slow.rate_pos,fun x => a.live _,fun x => ?_,fun x => ?_⟩
  · change 0<speed (small p) (M (p.slow.phaseAt x)) (V (p.slow.phaseAt x)) (state p (a.time x))
    rw [←a.position,←a.velocity,speed_eq (a.live _)]
    exact a.increasing _
  apply ((state_d (p:=p) (a.live _)).scomp x (a.time_d x)).congr_deriv
  change _=field (small p) (M (p.slow.phaseAt x)) (V (p.slow.phaseAt x)) (state p (a.time x))
  rw [field,←a.position,←a.velocity,speed_eq (a.live _)]

theorem path_period {u : ℝ} {k : ℕ} (b : p.Runs a u k) :
    Function.Periodic (path p a) (k*p.slow.step) := by
  intro x
  simp only [path,Function.comp_apply,b.translate,state,p.along_period b.lap _,
    p.across_period b.lap _,p.w_period b.lap _]

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.actual
#print axioms ClosedSimilarity.Limits.Phased.path_period
