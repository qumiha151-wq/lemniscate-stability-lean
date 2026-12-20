import SolitonClassification.Reflection.TailSubstitution

/-! # Smooth diagonal selection of a path or observable on the root graph -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {Z E G : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {y : Z → Data E} {a : Z} {p : E → Prop}

def diagonalPath : Data (Path G) →L[ℝ] Path G :=
  LinearMap.mkContinuous (σ:=RingHom.id ℝ) (E:=Data (Path G)) (F:=Path G)
    { toFun f := ⟨fun u => f u.1 u,(f.continuous.comp continuous_fst).eval continuous_id'⟩
      map_add' _ _ := by ext;rfl
      map_smul' _ _ := by ext;rfl } 1
    (fun z => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg z)).mpr ?_
      exact fun u => ((z u.1).norm_coe_le_norm u).trans (z.norm_coe_le_norm u.1))

theorem substitute_path {f : E → Path G} (h : ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ y u)
    (b : ∀ᶠ v in 𝓝 (y a ⊤), ContDiffAt ℝ ∞ f v ∧ p v) :
    ∃ (N : ℕ) (g : Z → Path G), ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ g u ∧
      ∀ n : Index, (N:Index)≤n → (∀ t, g u (n,t)=f (y u n) (n,t)) ∧ p (y u n) := by
  obtain ⟨N,Q,w⟩ := substitute h b
  refine ⟨N,fun u => diagonalPath (Q u),?_⟩
  filter_upwards [w] with u v
  have c := (diagonalPath (G:=G)).contDiff.contDiffAt.comp u v.1
  refine ⟨c,fun n j =>
    ⟨fun t => ?_,(v.2 n j).2⟩⟩
  have l := congrArg (fun k : Path G => k (n,t)) (v.2 n j).1
  exact l

theorem substitute_data {f : E → Data G} (h : ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ y u)
    (b : ∀ᶠ v in 𝓝 (y a ⊤), ContDiffAt ℝ ∞ f v ∧ p v) :
    ∃ (N : ℕ) (g : Z → Data G), ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ g u ∧
      ∀ n : Index, (N:Index)≤n → g u n=f (y u n) n ∧ p (y u n) := by
  obtain ⟨N,Q,w⟩ := substitute h b
  refine ⟨N,fun u => diagonal (.id Index) (Q u),?_⟩
  filter_upwards [w] with u v
  refine ⟨(diagonal (E:=G) (.id Index)).contDiff.contDiffAt.comp _ v.1,fun n j =>
    ⟨?_,(v.2 n j).2⟩⟩
  have l := congrArg (fun k : Data G => k n) (v.2 n j).1
  exact l

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.substitute_path
#print axioms ClosedSimilarity.Limits.Selected.Family.substitute_data
