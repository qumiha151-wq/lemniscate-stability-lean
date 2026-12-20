import SolitonClassification.Reflection.SectionLimits

/-! # Uniform first derivatives for the actual shooting graph and the integral defect -/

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

def UniformAt (g : Heights) (f : ℝ → ℝ) (a : ℝ) :=
  ∃ r : ℝ, 0<r ∧ ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ∀ t∈Metric.closedBall a r,
    ‖g t n-f t‖<ε ∧ ‖deriv (fun x => g x n) t-deriv f t‖<ε

theorem uniform_at {g : Heights} {f : ℝ → ℝ} {a : ℝ}
    (c : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ g t)
    (e : ∀ᶠ t in 𝓝 a, g t ⊤=f t) : UniformAt g f a := by
  obtain ⟨r,i,p⟩ := compact_graph c
  obtain ⟨s,j,v⟩ := Metric.mem_nhds_iff.mp e.eventually_nhds
  refine ⟨min r (s/2),lt_min i (by positivity),fun ε h => ?_⟩
  filter_upwards [p ε h] with n y t b
  have l : (fun x => g x ⊤) =ᶠ[𝓝 t] f :=
    v (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self j)) b)
  rw [←l.eq_of_nhds,←l.deriv_eq]
  exact y _ (Metric.closedBall_subset_closedBall (min_le_left _ _) b)

theorem first_shooting {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∃ (N : ℕ) (g : Heights) (Z : Pieces), (∀ᶠ t in 𝓝 a, Section g Z N t) ∧
      UniformAt g quarterMass a ∧ UniformAt (fun t => last getJ (Z t)) defect a ∧
      ∀ c : State →L[ℝ] ℝ, UniformAt (fun t => last c (Z t)) (fun t => c (far t)) a := by
  obtain ⟨N,g,Z,h⟩ := sections i
  have e (c : State →L[ℝ] ℝ) :
      UniformAt (fun t => last c (Z t)) (fun t => c (far t)) a :=
    uniform_at (h.mono fun _ b => b.endpoint_cd c) (h.mono fun _ b => b.endpoint c)
  exact ⟨N,g,Z,h,uniform_at (h.mono fun _ b => b.height) (h.mono fun _ b => b.graph),e getJ,e⟩

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.first_shooting
