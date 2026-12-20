import SolitonClassification.Cycles.CompactScaling

/-! # Recover an input limit from an injective limiting transport -/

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
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Carries.pull [ProperSpace E] {A : E →L[ℝ] E} {x y : ℕ → E}
    (h : Carries A x y) (a : Function.Injective A) {c : ℕ → ℝ} {v : E}
    (k : Tendsto (fun n => c n • y n) atTop (𝓝 (A v))) :
    Tendsto (fun n => c n • x n) atTop (𝓝 v) := by
  by_contra b
  obtain ⟨U,l,m⟩ := not_tendsto_iff_exists_frequently_notMem.mp b
  obtain ⟨ψ,u,r⟩ := extraction_of_frequently_atTop m
  let X (n : ℕ) := c (ψ n) • x (ψ n)
  obtain ⟨φ,w,t,z,e,i,j⟩ := compact_scale X
  have d := u.tendsto_atTop.comp w.tendsto_atTop
  have f : Tendsto (fun n => (shrink (X (φ n))*c (ψ (φ n))) • x (ψ (φ n)))
      atTop (𝓝 z) := by simp_rw [mul_smul];exact j
  have g := h (ψ ∘ φ) d _ z f
  simp_rw [Function.comp_apply,mul_smul] at g
  have v1 : z=t • v := a (by rw [map_smul];exact tendsto_nhds_unique g (i.smul (k.comp d)))
  have tn : t≠0 := by rintro rfl;simp [v1] at e
  have q := (i.inv₀ tn).smul j
  simp_rw [v1,inv_smul_smul₀ tn] at q
  obtain ⟨n,o⟩ := (q.eventually l).exists
  rw [inv_smul_smul₀ (shrink_pos _).ne'] at o
  exact r (φ n) o

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.Carries.pull
