import SolitonClassification.Reflection.EndpointSlope

/-! # Uniform convergence of scalar functions and their first derivatives -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

theorem compact_graph {S : ℝ → Data ℝ} {a : ℝ} (h : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ S z) :
    ∃ r : ℝ, 0<r ∧ ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ z∈Metric.closedBall a r,
        ‖S z n-S z ⊤‖<ε ∧
        ‖deriv (fun x => S x n) z-deriv (fun x => S x ⊤) z‖<ε := by
  let y (x : ℝ) := share (S x)
  have w : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ y z :=
    h.mono fun z j => (share (E:=ℝ)).contDiff.contDiffAt.comp z j
  obtain ⟨r,j,k⟩ := compact_family w
  obtain ⟨b,m,l⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min r (b/2),lt_min j (by positivity),fun ε i => ?_⟩
  filter_upwards [k ε i] with n p z t
  have g : ContDiffAt ℝ ∞ S z := l (Metric.closedBall_subset_ball
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self m)) t)
  have d := ((share (E:=ℝ)).contDiff.contDiffAt.comp z g).differentiableAt (by simp)
  have D (q : Index) :
      deriv (fun x => S x q) z=fderiv ℝ (fun x => fiber q (y x)) z 1 0 := by
    have a1 := ((fiber (E:=ℝ) q).hasFDerivAt.comp z d.hasFDerivAt)
    have a2 := (ContinuousMap.evalCLM ℝ (0:Interval) (M:=ℝ)).hasFDerivAt.comp z a1
    have u : HasFDerivAt (fun x => S x q) _ z := a2
    have e : HasFDerivAt (fun x => fiber q (y x)) _ z := a1
    rw [u.hasDerivAt.deriv,e.fderiv];rfl
  obtain ⟨v,u⟩ := p z (Metric.closedBall_subset_closedBall (min_le_left _ _) t)
  refine ⟨lt_of_le_of_lt ((fiber n (y z)-fiber ⊤ (y z)).norm_coe_le_norm 0) v,?_⟩
  rw [D,D]
  let A := fderiv ℝ (fun x => fiber n (y x)) z-fderiv ℝ (fun x => fiber ⊤ (y x)) z
  have e := A.le_opNorm 1
  rw [norm_one,mul_one] at e
  exact lt_of_le_of_lt (((A 1).norm_coe_le_norm 0).trans e) u

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.compact_graph
