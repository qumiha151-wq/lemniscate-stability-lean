import SolitonClassification.Cycles.SampleChain

/-! # Sampling every m waves produces a genuine finite cycle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {p : Profile} (g : p.slow.Chart)

theorem zero_vertex (r : ℝ) (m : ℕ) : vertices g r m 0=bodyAt g r := by
  simp [vertices,duration]

theorem repeated {m d : ℕ} {v : ℝ} (u : p.Runs g v (d*m)) (r : ℝ) :
    Function.Periodic (vertices g r m) d := by
  intro i
  rw [vertices,vertices,show duration p ((i+d)*m)+r=
    duration p (i*m)+r+↑(d*m)*p.slow.step by unfold duration;push_cast;ring]
  exact sampled_period g u _

theorem sublap {m : ℕ} (i : 0<m) {r : ℝ} (e : vertices g r m 1=vertices g r m 0) :
    ∃ v, p.Runs g v m := by
  rw [zero_vertex,vertices,one_mul,duration,add_comm] at e
  exact run_of_sample g i e

theorem total_mass {d k N : ℕ} (c : d*k=2*N) (j : 0<d) (a : ℝ) :
    elapsedAt (2*N) a/d*2=elapsedAt (2*k) a := by
  rw [←c,elapsedAt,elapsedAt]
  push_cast
  field_simp

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.repeated
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.sublap
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.total_mass
