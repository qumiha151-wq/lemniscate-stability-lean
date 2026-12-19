import SolitonClassification.Limits.EndGap

/-! # Classification of limiting motions away from the residual zero set -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Chain.structure_on {Y W : ℝ → ℂ} (a : Chain Y W) {s : ℝ} (h : 0<reach Y W s) :
    (∃ c∈region Y W s, c∈centers Y W) ∧
    (∃ v : ℂ, v≠0 ∧ ∀ x∈region Y W s, ∃ r q : ℝ, Y x=(r:ℂ)*v ∧ W x=(q:ℂ)*v) ∧
    (∀ u t, u≤t → Icc u t ⊆ region Y W s → (meeting Y W u t).Finite) ∧
    ∀ x∈region Y W s, x∉interfaces Y W →
      (0<‖W x‖ ∧ ‖deriv Y x‖=γ) ∨ ((∀ᶠ y in 𝓝 x, W y=0) ∧ ‖deriv Y x‖=1) := by
  refine ⟨a.region_center h,a.common_line isPreconnected_connectedComponentIn
    (fun _ i => live i) (member_region h),
    fun _ _ l j => a.finite_meeting l (fun _ i => live (j i)),fun x i k => ?_⟩
  by_cases w : W x=0
  · have g := a.quiet_near w (live i) k
    exact .inr ⟨g,(a.radial g (by simpa only [reach_zero w] using live i)).2.1⟩
  have u := norm_pos_iff.mpr w
  exact .inl ⟨u,a.speed u⟩

theorem FullTrace.ellipse_or_chain {Y W : ℝ → ℂ} (a : FullTrace Y W) :
    Ellipse Y W ∨ Chain Y W := by
  by_cases h : Y 0=0
  · exact .inr ⟨a,h⟩
  exact .inl (a.ellipse h)

theorem high_stress_chains (p : ℕ → Profile) (h : Tendsto (fun n => (p n).H) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W,
      Convergence (fun n => (p (φ n)).slow) Y W ∧ (Ellipse Y W ∨ Chain Y W) := by
  obtain ⟨φ,i,Y,W,g⟩ := Profile.compact h
  exact ⟨φ,i,Y,W,g,(Profile.full_trace g).ellipse_or_chain⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.structure_on
#print axioms ClosedSimilarity.Limits.FullTrace.ellipse_or_chain
#print axioms ClosedSimilarity.Limits.high_stress_chains
