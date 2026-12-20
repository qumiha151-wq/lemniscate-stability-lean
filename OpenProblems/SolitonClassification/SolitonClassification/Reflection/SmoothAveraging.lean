import SolitonClassification.Reflection.SmoothTail

/-! # Smooth families from a single averaged orbit, with all large frequencies solved together -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace Sampler
variable (b : Sampler V E)

open Family.Pointwise
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set (P × E)} {F : P × E → V}

variable [CompleteSpace P] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : Sampler V E} {a : Z} {q : Z → Data P} {x : Z → Data E} {z : ℝ → E}

theorem Solves.averaging
    (r : b.Solves F U ⊤ (q a ⊤) (x a ⊤) z)
    (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U)
    (c : ∀ᶠ v in 𝓝 a, ContDiffAt ℝ ∞ q v)
    (d : ∀ᶠ v in 𝓝 a, ContDiffAt ℝ ∞ x v) :
    ∃ (N : ℕ) (S : Z → Path E), EqOn (slice (S a) ⊤) z (Icc 0 1) ∧
      ∀ᶠ v in 𝓝 a, ContDiffAt ℝ ∞ S v ∧
        ∀ n : Index, (N:Index)≤n → b.Solves F U n (q v n) (x v n) (slice (S v) n) := by
  let w (v : Z) : Input P E := (share (q v),share (x v))
  have g : ∀ᶠ v in 𝓝 a, ContDiffAt ℝ ∞ w v := by
    filter_upwards [c,d] with v y u
    exact (((share (E:=P)).contDiff.contDiffAt).comp v y).prodMk
      (((share (E:=E)).contDiff.contDiffAt).comp v u)
  obtain ⟨N,G,k⟩ := r.smooth_tail i s (a:=w a) (fun _ => rfl) (fun _ => rfl)
  have m : ∀ᶠ v in 𝓝 a, ContDiffAt ℝ ∞ (G ∘ w) v ∧ ∀ n : Index, (N:Index)≤n →
      b.Solves F U n (q v n) (x v n) (slice (G (w v)) n) := by
    filter_upwards [g,g.self_of_nhds.continuousAt.eventually k] with v l y
    exact ⟨y.1.comp v l,fun n h => y.2 n h _ _ (fun _ => rfl) (fun _ => rfl)⟩
  exact ⟨N,G ∘ w,(m.self_of_nhds.2 ⊤ le_top).unique r i s,m⟩

end Sampler

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sampler.Solves.averaging
