import SolitonClassification.Counting.StripOffsets

/-! # It is enough to check a putative counterexample along converging pairs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

variable {N k r : ℕ}
namespace Visit
variable (v : Visit N k r)

theorem reduce_hits {P : ℕ → ℝ → ℝ → Prop}
    (h : ∀ {φ : ℕ → ℕ} (f : StrictMono φ) {x y : ℕ → ℝ} {u w : ℝ},
      (∀ n, (v.sub f).Hit n (x n) (y n)) → u∈Icc (-crest) crest →
      Tendsto x atTop (𝓝 u) → Tendsto y atTop (𝓝 w) → ∀ᶠ n in atTop, P (φ n) (x n) (y n)) :
    ∀ᶠ n in atTop, ∀ x y, v.Hit n x y → P n x y := by
  by_contra! q
  obtain ⟨φ,f,b⟩ := extraction_of_frequently_atTop q
  choose x y z e using b
  have a : ∀ n, (v.sub f).Hit n (x n) (y n) := z
  obtain ⟨X,j,Y,ψ,g,l,m⟩ := (v.sub f).compact (x:=x) (y:=y) (Eventually.of_forall a)
  obtain ⟨n,w⟩ := (h (f.comp g) (fun n => z (ψ n)) j l m).exists
  exact e (ψ n) w

theorem limits (i : 0<k) {x y : ℕ → ℝ} {u w : ℝ}
    (p : ∀ n, v.Hit n (x n) (y n)) (j : u∈Icc (-crest) crest)
    (a : Tendsto x atTop (𝓝 u)) (b : Tendsto y atTop (𝓝 w)) :
    u∈Ioo (-crest) crest ∧ label u=(r:ℝ)/N ∧ w=u :=
  (v.turns.round_return v.index i v.residue_eq).limits v.start v.many j
    (v.turns.interior v.index i v.residue_eq) a b (Eventually.of_forall fun n => (p n).2.2)

end Visit

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.reduce_hits
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.limits
