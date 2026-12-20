import SolitonClassification.Gap.RelativeDefect

/-! # Remove the orientation choice and all chart hypotheses from the relative defect law -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential

def relativeScale (p : Circuit) := (p.H⁻¹)^2/p.minimumStress^2
def jump (p : Circuit) (l : ℝ) :=
  (spin (2*Physical.turn p l)-1)/((relativeScale p:ℂ)*Physical.turn p l)

theorem Support.relativeScale_eq (s : Support) : relativeScale s.p=s.scale := by
  have h : 0<floor s.p := s.νp
  rw [relativeScale,←floor_sq h,←pow_mul,show 2*2=4 by decide]
  rfl

theorem Support.jump_eq (s : Support) : jump s.p s.l=s.quotient := by
  rw [jump,s.relativeScale_eq]
  rfl

namespace Intermediate
variable {p : ℕ → Circuit} {l : ℕ → ℝ} (i : Intermediate p)
include i

theorem reindex {φ : ℕ → ℕ} (h : Tendsto φ atTop atTop) : Intermediate (p ∘ φ) :=
  ⟨fun _ => i.pos _,i.thin.comp h,i.scale.comp h⟩

theorem reduce {P : Circuit → ℝ → Prop} (j : ∀ n, (p n).SupportLap (l n))
    (c : ∃ B, ∀ n, |Physical.turn (p n) (l n)|≤B)
    (m : ∀ {s : ℕ → Support} {k : ℝ}, Aligned s k → ∀ᶠ n in atTop, P (s n).p (s n).l) :
    ∀ᶠ n in atTop, P (p n) (l n) := by
  by_contra v
  have f : ∃ᶠ n in atTop, ¬P (p n) (l n) := by simpa [frequently_atTop] using v
  obtain ⟨φ,h,r⟩ := choose_tail (f.and_eventually i.charts)
  let s : ℕ → Support := fun n => ⟨p (φ n),(r n).2.some,l (φ n),j _⟩
  obtain ⟨B,b⟩ := c
  have a : Intermediate (fun n => (s n).p) := i.reindex h
  obtain ⟨k,ψ,_,q⟩ := choose_aligned a ⟨B,fun _ => b _⟩
  obtain ⟨n,e⟩ := (m q).exists
  exact (r (ψ n)).1 e

theorem drift_law (j : ∀ n, (p n).SupportLap (l n)) (c : ∃ B, ∀ n, |Physical.turn (p n) (l n)|≤B) :
    Tendsto (fun n => jump (p n) (l n)) atTop (𝓝 ((slopeGap:ℂ)*Complex.I)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  apply i.reduce (P := fun p l => dist (jump p l) ((slopeGap:ℂ)*Complex.I)<ε) j c
  intro s k a
  simp only [Support.jump_eq]
  exact Metric.tendsto_nhds.mp a.quotient ε h

end Intermediate

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Intermediate.drift_law
