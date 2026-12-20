import SolitonClassification.Gap.PitchRemainder

/-! # Polynomial growth and derivatives of the scalar coefficients on a driven arc -/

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

def sampleScalar (f : ℝ → ℝ → ℝ) (s : Support) (t : ℝ) := f (s.A.x t) (s.A.y t)

structure Coefficient (n : ℕ) (f : ℝ → ℝ → ℝ) : Prop where
  size : Size n (sampleScalar f)
  speed : ∃ g, Size (n+1) g ∧ ∀ (s : Support) t, HasDerivAt (sampleScalar f s) (s.σ t*g s t) t

namespace Coefficient
variable {f g : ℝ → ℝ → ℝ} {m n : ℕ}

theorem constant (r : ℝ) : Coefficient 0 (fun _ _ => r) := by
  refine ⟨Size.const r,fun _ _ => 0,(Size.const 0).raise (by decide),fun s t => ?_⟩
  rw [mul_zero]
  exact hasDerivAt_const _ _

theorem x : Coefficient 1 (fun x _ => x) :=
  ⟨Size.x,_,Size.along,fun s t => (s.orbit t).dx⟩

theorem y : Coefficient 1 (fun _ y => y) :=
  ⟨Size.y,_,Size.normal,fun s t => (s.orbit t).dy⟩

theorem mul (a : Coefficient m f) (b : Coefficient n g) :
    Coefficient (m+n) (fun x y => f x y*g x y) := by
  obtain ⟨u,h,i⟩ := a.speed
  obtain ⟨v,k,l⟩ := b.speed
  have h₁ := h.mul b.size
  rw [show m+1+n=m+n+1 by omega] at h₁
  have h₂ := a.size.mul k
  rw [←Nat.add_assoc] at h₂
  refine ⟨a.size.mul b.size,_,h₁.add h₂,fun s t => ?_⟩
  apply ((i s t).mul (l s t)).congr_deriv
  ring

theorem raise (h : Coefficient m f) (p : m≤n) : Coefficient n f := by
  obtain ⟨u,r,d⟩ := h.speed
  exact ⟨h.size.raise p,u,r.raise (by omega),d⟩

theorem sq (h : Coefficient m f) : Coefficient (m+m) (fun x y => f x y^2) := by
  simpa only [pow_two] using h.mul h

end Coefficient

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Coefficient.mul
#print axioms ClosedSimilarity.Limits.Selected.Gap.Coefficient.raise
