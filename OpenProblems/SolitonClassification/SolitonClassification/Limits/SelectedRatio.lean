import SolitonClassification.Limits.CircleRigidity

/-! # Identify every nondegenerate support limit and characterize the circular case -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (g : ∀ n, (p n).circuit.slow.Chart)

include a e

theorem selected_ratio {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (j : ∀ n, HalfReturn (p n) (u n))
    (f : ∀ n, ¬(p n).TwoRoots) : ratio Y=target := by
  have r := e.ratio_bounds.1
  have d : 0<ratio Y^2/2 := by positivity
  have h := (a.minimum_support_limit e l b).eventually_const_lt
    (half_lt_self (sq_pos_of_pos r))
  obtain ⟨φ,i,k⟩ := extraction_of_frequently_atTop h.frequently
  apply ((a.extract i).drift_selection e d (fun n => (k n).le)
    (l.comp i.tendsto_atTop) (fun _ => b _) (fun _ => j _)).resolve_left
  intro c
  obtain ⟨n,v⟩ := (a.circle_rigidity e c l b j).exists
  exact f n v

theorem circular_iff {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (j : ∀ n, HalfReturn (p n) (u n)) :
    ratio Y=1 ↔ ∀ᶠ n in atTop, (p n).TwoRoots := by
  refine ⟨fun c => a.circle_rigidity e c l b j,fun c => ?_⟩
  obtain ⟨φ,i,k⟩ := extraction_of_frequently_atTop c.frequently
  obtain ⟨_,_,_,m⟩ := two_collapse (a.extract i).high k
  have v := tendsto_nhds_unique ((a.minimum_support_limit e l b).comp i.tendsto_atTop) m
  exact (sq_eq_sq₀ e.ratio_bounds.1.le zero_le_one).mp (by simpa only [one_pow] using v)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.selected_ratio
#print axioms ClosedSimilarity.Limits.Convergence.circular_iff
