import SolitonClassification.Reflection.EndpointMaps

/-! # Solving the first reflection condition with the exact limiting graph -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

abbrev Heights := ℝ → Data ℝ
abbrev Pieces := ℝ → Path State

theorem sectionX_zero {N : ℕ} {S : Flights} {t : ℝ}
    (p : Running N S (t,quarterMass t)) :
    sectionX S (t,quarterMass t) ⊤=0 := by
  rw [p.result]
  have e := orbit_quarter (t:=t) p.1
  exact congrArg (fun z : State => z.1.1) e

theorem mass_cont : Continuous quarterMass := by unfold quarterMass;fun_prop

def HeightsValid (S : Flights) (M : ℕ) (g : Heights) (t : ℝ) :=
  ContDiffAt ℝ ∞ g t ∧ g t ⊤=quarterMass t ∧
    ∀ n : Index, (M:Index)≤n → sectionX S (t,g t n) n=0

theorem shoot_position {S : Flights} {N : ℕ} {a : ℝ} (i : a∈Ioo (0:ℝ) 1)
    (p : ∀ᶠ v in 𝓝 (a,quarterMass a), Running N S v) :
    ∃ (M : ℕ) (g : Heights), ∀ᶠ t in 𝓝 a, HeightsValid S M g t := by
  obtain ⟨M,g,r,c,j,k,_,u⟩ := Shooting.fixed (T:=0)
    (p.mono fun _ h => h.x_cd) (simple_return i p) (sectionX_zero p.self_of_nhds)
  have d := (continuous_id'.prodMk mass_cont).tendsto a
  refine ⟨M,g,?_⟩
  filter_upwards [u,d.eventually p,(mass_cont.tendsto a).eventually (Metric.ball_mem_nhds _ j)]
    with t e b y
  have w := sectionX_zero b
  exact ⟨e.1,(e.2 ⊤ le_top).unique k y w,fun n l => (e.2 n l).equation⟩

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.shoot_position
