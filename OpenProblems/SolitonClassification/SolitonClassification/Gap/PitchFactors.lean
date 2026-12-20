import SolitonClassification.Gap.ComplexBounds

/-! # Estimates retaining the vanishing pitch in each real coordinate -/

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

def DrivenSize (n : ℕ) (f : Support → ℝ → ℝ) :=
  PitchSize n (fun s t => (f s t:ℂ))

namespace DrivenSize
variable {f g : Support → ℝ → ℝ} {m n : ℕ}

theorem add (h : DrivenSize n f) (k : DrivenSize n g) : DrivenSize n (fun s t => f s t+g s t) := by
  unfold DrivenSize
  simp only [Complex.ofReal_add]
  exact Estimate.add h k

theorem neg (h : DrivenSize n f) : DrivenSize n (fun s t => -f s t) := by
  unfold DrivenSize
  simp only [Complex.ofReal_neg]
  exact Estimate.neg h

theorem mul (h : DrivenSize m f) (k : Size n g) : DrivenSize (m+n) (fun s t => f s t*g s t) := by
  unfold DrivenSize
  simp only [Complex.ofReal_mul]
  exact Estimate.mul h (Estimate.lift k)

theorem linear (h : ∀ s t, |f s t|≤|s.p.b|) : DrivenSize 0 f := by
  refine ⟨1,one_pos,fun s t => ?_⟩
  rw [one_mul,pow_zero,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact h s t

theorem a : DrivenSize 0 (fun s _ => s.p.a-1) := linear fun s _ => Physical.defect s.p
theorem b : DrivenSize 0 (fun s _ => s.p.b) := linear fun _ _ => le_rfl
theorem sx : DrivenSize 0 Support.sourceX :=
  (a.mul (Size.wave u)).add (b.mul (Size.wave vW))
theorem sy : DrivenSize 0 Support.sourceY :=
  (a.neg.mul (Size.wave vW)).add (b.mul (Size.wave u))

theorem tilt (P Q : Wave) : DrivenSize 0 (fun s => s.tilt P Q) :=
  (sx.mul (Size.wave P)).add (sy.mul (Size.wave Q))

theorem anti (P Q : Wave) : DrivenSize 0 (fun s => s.antitilt P Q) :=
  (a.mul (Size.wave _)).add (b.mul (Size.wave _))

end DrivenSize

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.DrivenSize.tilt
#print axioms ClosedSimilarity.Limits.Selected.Gap.DrivenSize.anti
