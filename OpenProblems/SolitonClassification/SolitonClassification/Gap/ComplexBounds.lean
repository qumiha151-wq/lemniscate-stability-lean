import SolitonClassification.Gap.DrivenEnergy

/-! # Polynomial estimates with a common scalar weight -/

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

def Estimate (w : Support → ℝ) (n : ℕ) (F : Support → ℝ → ℂ) :=
  ∃ c : ℝ, 0<c ∧ ∀ s t, ‖F s t‖≤c*w s*s.height t^n

abbrev RegularSize := Estimate (fun _ => 1)
abbrev PitchSize := Estimate (fun s => |s.p.b|)

namespace Estimate
variable {F G : Support → ℝ → ℂ} {w : Support → ℝ} {m n : ℕ}

theorem lift {f : Support → ℝ → ℝ} (h : Size n f) :
    RegularSize n (fun s t => (f s t:ℂ)) := by
  obtain ⟨c,i,b⟩ := h
  exact ⟨c,i,fun s t => by rw [Complex.norm_real,Real.norm_eq_abs,mul_one];exact b s t⟩

theorem add (h : Estimate w n F) (g : Estimate w n G) :
    Estimate w n (fun s t => F s t+G s t) := by
  obtain ⟨a,i,p⟩ := h
  obtain ⟨b,j,q⟩ := g
  refine ⟨a+b,by positivity,fun s t => (norm_add_le _ _).trans ?_⟩
  rw [add_mul,add_mul]
  exact add_le_add (p s t) (q s t)

theorem neg (h : Estimate w n F) : Estimate w n (fun s t => -F s t) := by
  simpa only [Estimate,norm_neg] using h

theorem sub (h : Estimate w n F) (g : Estimate w n G) :
    Estimate w n (fun s t => F s t-G s t) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Estimate w m F) (g : RegularSize n G) :
    Estimate w (m+n) (fun s t => F s t*G s t) := by
  obtain ⟨a,i,p⟩ := h
  obtain ⟨b,j,q⟩ := g
  refine ⟨a*b,by positivity,fun s t => ?_⟩
  rw [norm_mul]
  apply (mul_le_mul (p s t) (q s t) (norm_nonneg _) ((norm_nonneg _).trans (p s t))).trans
  rw [pow_add]
  exact le_of_eq (by ring)

theorem rev (h : Estimate w m F) (g : RegularSize n G) :
    Estimate w (m+n) (fun s t => G s t*F s t) := by
  simpa only [mul_comm] using h.mul g

theorem imag (h : Estimate w n F) : Estimate w n (fun s t => F s t*Complex.I) := by
  simpa only [Estimate,norm_mul,Complex.norm_I,mul_one] using h

theorem pair {f g : Support → ℝ → ℝ} (h : Estimate w n (fun s t => (f s t:ℂ)))
    (q : Estimate w n (fun s t => (g s t:ℂ))) : Estimate w n (fun s t => coord (f s t) (g s t)) :=
  h.add q.imag

end Estimate

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Estimate.mul
#print axioms ClosedSimilarity.Limits.Selected.Gap.Estimate.pair
